import OMAReductions.R_OeisA7406_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
# Cubic residue of a reciprocal-square harmonic sum

For p > 31 and H(t) the sum of reciprocal squares, suppose p² divides
the reduced numerator at t. The scaled parent H(t)/p² then has a unit
denominator. Expanding the reciprocal squares in complete unit blocks
modulo p³ shows their residue is independent of the block index.
The remaining r terms supply the explicit last-digit correction in H3.
-/

section

/- Partial base-p blocks of a reciprocal-square sum, with arbitrary p-adic precision.
The residue relation uses an unreduced fraction with an invertible denominator. -/

namespace OMA.HarmonicDigit
open Finset

def harmonic (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ)^2

/-- A rational represented by a fraction whose denominator is a unit modulo M,
together with its residue. The harmonic sums in this application are nonnegative. -/
def Represents (M : ℕ) (x : ℚ) (z : ZMod M) : Prop :=
  ∃ a b : ℕ, b ≠ 0 ∧ b.Coprime M ∧ x = (a : ℚ)/b ∧ (a : ZMod M) = z*(b : ZMod M)

theorem Represents.add {M : ℕ} {x y : ℚ} {z w : ZMod M}
    (hx : Represents M x z) (hy : Represents M y w) : Represents M (x+y) (z+w) := by
  obtain ⟨a,b,hb,hbc,rfl,ha⟩ := hx
  obtain ⟨c,d,hd,hdc,rfl,hc⟩ := hy
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,hbc.mul_left hdc,?_,?_⟩
  · push_cast
    field_simp
  · push_cast
    rw [ha,hc]
    ring

theorem inv_square_rep {M k : ℕ} (hk : k ≠ 0) (hc : k.Coprime M) :
    Represents M (1 / (k : ℚ)^2) (((k : ZMod M)⁻¹)^2) := by
  refine ⟨1,k^2,pow_ne_zero _ hk,hc.pow_left _,?_,?_⟩
  · simp
  · push_cast
    rw [← mul_pow, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime k M).mpr hc), one_pow]

/-- Vanishing of the residue detects divisibility of the reduced numerator. -/
theorem Represents.dvd_num_iff {M : ℕ} {x : ℚ} {z : ZMod M} (h : Represents M x z) :
    M ∣ x.num.natAbs ↔ z = 0 := by
  obtain ⟨a,b,hb,hc,hx,ha⟩ := h
  have hbi : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hb
  have hfrac : x = Rat.divInt (a : ℤ) (b : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; exact hx
  have hnd : x.num.natAbs ∣ a := by
    have H := Rat.num_dvd (a : ℤ) hbi
    rw [← hfrac] at H
    simpa using Int.natAbs_dvd_natAbs.mpr H
  have cross := (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr x.den_ne_zero) hbi).mp
    (x.num_divInt_den.trans hfrac)
  have cross' : x.num.natAbs*b = a*x.den := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs cross
  constructor
  · intro hd
    have haz := (ZMod.natCast_eq_zero_iff ..).mpr (hd.trans hnd)
    rw [ha] at haz
    exact ((ZMod.isUnit_iff_coprime b M).mpr hc).mul_right_cancel (by simpa using haz)
  · rintro rfl
    have hd : M ∣ a := (ZMod.natCast_eq_zero_iff a M).mp (by simpa using ha)
    apply hc.symm.dvd_of_dvd_mul_right
    rw [cross']
    exact hd.trans (dvd_mul_right _ _)

private theorem harmonic_succ (n : ℕ) :
    harmonic (n+1) = harmonic n + 1 / ((n+1 : ℕ) : ℚ)^2 := by
  unfold harmonic
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]

/-- A closed formula for the residue test on each child of the same prefix, all
computed as partial sums of units in the fixed finite ring. -/
theorem digit_residue {p e t : ℕ} (hp : p.Prime) {z : ZMod (p^e)}
    (hbase : Represents (p^e) (harmonic (t*p)) z) {r : ℕ} (hr : r < p) :
    Represents (p^e) (harmonic (t*p+r))
      (z + ∑ j ∈ range r, ((((t*p+j+1 : ℕ) : ZMod (p^e))⁻¹)^2)) := by
  induction r with
  | zero => simpa using hbase
  | succ r ih =>
    have hk : ¬ p ∣ t*p+r+1 := by
      rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_left p t)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    have hc := (((Nat.Prime.coprime_iff_not_dvd hp).mpr hk).symm).pow_right e
    rw [← Nat.add_assoc, harmonic_succ, sum_range_succ, ← add_assoc]
    exact (ih (by omega)).add (inv_square_rep (by omega) hc)

theorem digit_dvd_iff {p e t : ℕ} (hp : p.Prime) {z : ZMod (p^e)}
    (hbase : Represents (p^e) (harmonic (t*p)) z) {r : ℕ} (hr : r < p) :
    p^e ∣ OeisA7406.a (t*p+r) ↔
      z + ∑ j ∈ range r, ((((t*p+j+1 : ℕ) : ZMod (p^e))⁻¹)^2) = 0 :=
  (digit_residue hp hbase hr).dvd_num_iff

end OMA.HarmonicDigit

end

section

namespace OMA.HarmonicBlocks

/-- The second-order correction term for an inverse square is exact when the
shift has cube zero. Both denominators are explicit units in the chosen ring. -/
theorem inverse_square_shift {R : Type*} [CommRing R] (a b : Rˣ) (t : R)
    (hb : (b : R) = (a : R) + t) (ht : t ^ 3 = 0) :
    (↑(b⁻¹) : R)^2 =
      (↑(a⁻¹) : R)^2 - 2*t*(↑(a⁻¹) : R)^3 + 3*t^2*(↑(a⁻¹) : R)^4 := by
  let v : R := ↑(a⁻¹)
  have av : (a:R)*v = 1 := a.mul_inv
  have invprod : (↑(b⁻¹) : R) * (b : R) = 1 := b.inv_mul
  have bpair : (b:R) * v = 1+t*v := by rw [hb, add_mul, av]
  have cancelled : ((b:R)*v)^2 * (1-2*t*v+3*(t*v)^2) = 1 := by
    rw [bpair]
    linear_combination (4*v^3+3*t*v^4)*ht
  change (↑(b⁻¹) : R)^2 = v^2 - 2*t*v^3 + 3*t^2*v^4
  calc
    _ = (↑(b⁻¹) : R)^2 * (((b:R)*v)^2 * (1-2*t*v+3*(t*v)^2)) := by rw [cancelled, mul_one]
    _ = ((↑(b⁻¹) : R)*(b:R))^2 * (v^2 - 2*t*v^3 + 3*t^2*v^4) := by ring
    _ = _ := by rw [invprod, one_pow, one_mul]

end OMA.HarmonicBlocks

end

section

/- Cancellation of reciprocal cubes and fourth powers over complete prime blocks. -/

open Finset
open scoped Fin.CommRing
namespace OMA.HarmonicBlocks

theorem full_inv_fourth_mod_prime (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    (∑ j ∈ range (p-1), (((j+1 : ℕ) : ZMod p)⁻¹)^4) = 0 := by
  classical
  have : NeZero p := ⟨by omega⟩
  have hv : (∑ x : ZMod p, (x⁻¹)^4) = 0 := by
    calc
      _ = ∑ x : ZMod p, x^4 := Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (by intro x; rfl)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 4 (by rw [ZMod.card]; omega)
  have hcast (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
    have h := map_natCast (ZMod.finEquiv p) i.val
    rwa [Fin.cast_val_eq_self] at h
  have hr : (∑ j ∈ range p, ((j : ZMod p)⁻¹)^4) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ x : ZMod p, x⁻¹^4 :=
        Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ (by intro i; simp [hcast])
      _ = 0 := hv
  have heq : p = p-1+1 := by omega
  conv at hr => lhs; arg 1; rw [heq]
  rw [sum_range_succ'] at hr
  simpa using hr

private theorem reflection_inv_cube {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hk' : k < p) :
    (((p-k : ℕ) : ZMod (p^2))⁻¹)^3 =
      -(((k : ZMod (p^2))⁻¹)^3) - 3*(p : ZMod (p^2))*((k : ZMod (p^2))⁻¹)^4 := by
  let R := ZMod (p^2)
  let x : R := k
  let v : R := (k : ZMod (p^2))⁻¹
  let t : R := p
  have ht : t^2 = 0 := by
    change (p : ZMod (p^2))^2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have unit : IsUnit (k : ZMod (p^2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr
      (Nat.not_dvd_of_pos_of_lt hk hk')
  have hx : x*v = 1 := ZMod.mul_inv_of_unit _ unit
  have hneg : (t-x)*(-v-t*v^2) = 1 := by
    linear_combination (1+t*v)*hx - v^2*ht
  have hi : (((p-k : ℕ) : ZMod (p^2))⁻¹) = -v-t*v^2 := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [Nat.cast_sub hk'.le]
    exact hneg
  rw [hi]
  change (-v-t*v^2)^3 = -v^3 - 3*t*v^4
  linear_combination (-3*v^5-t*v^6)*ht

private theorem mul_prime_eq_zero_of_cast {p : ℕ} (hp : p.Prime)
    (z : ZMod (p^2))
    (hz : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) z = 0) :
    (p : ZMod (p^2))*z = 0 := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z] at hz ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hz
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ((congrArg (fun n : ℕ => n ∣ p*z.val) (pow_two p)).mpr (Nat.mul_dvd_mul_left p hz))

theorem full_inv_cube_mod_sq (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    (∑ j ∈ range (p-1), (((j+1 : ℕ) : ZMod (p^2))⁻¹)^3) = 0 := by
  have prime : p.Prime := Fact.out
  let four := ∑ j ∈ range (p-1), (((j+1 : ℕ) : ZMod (p^2))⁻¹)^4
  have hfour : (p : ZMod (p^2))*four = 0 := by
    apply mul_prime_eq_zero_of_cast prime
    dsimp only [four]
    rw [map_sum]
    convert full_inv_fourth_mod_prime p hp using 1
    apply sum_congr rfl
    intro j hj
    rw [map_pow]
    congr 1
    let f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    have hlt : j+1 < p := by have := mem_range.mp hj; omega
    have unit := (ZMod.isUnit_natCast_iff_not_dvd_pow (p:=p) (d:=2) prime (by decide)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j+1) hlt)
    have h := congrArg f (ZMod.mul_inv_of_unit _ unit)
    rw [map_mul, map_natCast, map_one] at h
    exact (ZMod.inv_eq_of_mul_eq_one _ _ _ h).symm
  let f (i : ℕ) := (((i+1 : ℕ) : ZMod (p^2))⁻¹)^3
  have hsum := sum_range_reflect f (p-1)
  have pair :
      (∑ j ∈ range (p-1), f (p-1-1-j)) =
      -(∑ j ∈ range (p-1), f j) - 3*((p : ZMod (p^2))*four) := by
    dsimp only [four]
    rw [← sum_neg_distrib, ← mul_assoc, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have hlt : j+1 < p := by have := mem_range.mp hj; omega
    have he : p-1-1-j+1 = p-(j+1) := by omega
    dsimp only [f]
    rw [he]
    exact reflection_inv_cube prime (by omega) hlt
  rw [hfour, mul_zero, sub_zero] at pair
  have hh : (2 : ZMod (p^2)) * (∑ j ∈ range (p-1), f j) = 0 := by
    linear_combination hsum.symm.trans pair
  have hut : IsUnit (2 : ZMod (p^2)) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) prime (by decide : 0<2)).mpr
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact hut.mul_left_cancel (by simpa only [mul_zero] using hh : _ = (2 : ZMod (p^2))*0)

theorem reduce_inv_sum {p e f d : ℕ} (hp : p.Prime) (he : 0 < e) (hef : e ≤ f)
    (n : ℕ := p-1) (hn : n ≤ p-1 := by omega) :
    ZMod.castHom (pow_dvd_pow p hef) (ZMod (p^e))
        (∑ j ∈ range n, (((j+1 : ℕ) : ZMod (p^f))⁻¹)^d) =
      ∑ j ∈ range n, (((j+1 : ℕ) : ZMod (p^e))⁻¹)^d := by
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_pow]
  congr 1
  let g := ZMod.castHom (pow_dvd_pow p hef) (ZMod (p^e))
  have hlt : j+1 < p := by have := mem_range.mp hj; omega
  have unit := (ZMod.isUnit_natCast_iff_not_dvd_pow (p:=p) (d:=f) hp (by omega)).mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j+1) hlt)
  have h := congrArg g (ZMod.mul_inv_of_unit _ unit)
  rw [map_mul, map_natCast, map_one] at h
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ h).symm

private theorem scale_zero_of_reduction {p e f k : ℕ} (hp : p.Prime) (hef : e ≤ f)
    (hk : f = k+e) (z : ZMod (p^f))
    (hz : ZMod.castHom (pow_dvd_pow p hef) (ZMod (p^e)) z = 0) :
    (p : ZMod (p^f))^k * z = 0 := by
  have : NeZero (p^f) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z] at hz ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hz
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hpow : p^f = p^k*p^e := by rw [hk, pow_add]
  exact (congrArg (fun n : ℕ => n ∣ p^k*z.val) hpow).mpr (Nat.mul_dvd_mul_left _ hz)

theorem prime_mul_full_inv_cube (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    (p : ZMod (p^3)) * (∑ j ∈ range (p-1), (((j+1 : ℕ) : ZMod (p^3))⁻¹)^3) = 0 := by
  have h := scale_zero_of_reduction (p:=p) (e:=2) (f:=3) (k:=1) Fact.out
    (by decide) (by decide) _ ((reduce_inv_sum (p:=p) (e:=2) (f:=3) (d:=3) Fact.out
      (by decide) (by decide)).trans (full_inv_cube_mod_sq p hp))
  simpa only [pow_one] using h

theorem prime_sq_mul_full_inv_fourth (p : ℕ) [Fact p.Prime] (hp : 5 < p) :
    (p : ZMod (p^3))^2 * (∑ j ∈ range (p-1), (((j+1 : ℕ) : ZMod (p^3))⁻¹)^4) = 0 := by
  have hz : (∑ j ∈ range (p-1), (((j+1 : ℕ) : ZMod (p^1))⁻¹)^4) = 0 := by
    have h (n : ℕ) (hn : n=p) : (∑ j ∈ range (p-1), (((j+1 : ℕ) : ZMod n)⁻¹)^4) = 0 := by
      subst n
      exact full_inv_fourth_mod_prime p hp
    exact h (p^1) (pow_one p)
  exact scale_zero_of_reduction (p:=p) (e:=1) (f:=3) (k:=2) Fact.out
    (by decide) (by decide) _ ((reduce_inv_sum (p:=p) (e:=1) (f:=3) (d:=4) Fact.out
      (by decide) (by decide)).trans hz)

end OMA.HarmonicBlocks

end

section

/- Uniform inverse-square sums for complete blocks modulo the prime square. -/

open Finset
namespace OMA.HarmonicBlocks

theorem shift_coprime {p : ℕ} (hp : p.Prime) (k i e : ℕ) (hi : i+1 < p) :
    (k*p+i+1).Coprime (p^e) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_left p k)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hi

end OMA.HarmonicBlocks

end

section

/- Exact rational decomposition and reduction of complete unit blocks. -/

namespace OMA.HarmonicBlocks
open Finset OMA.HarmonicDigit

private def chunk (p k : ℕ) : ℚ :=
  ∑ i ∈ range (p-1), (1 : ℚ)/((k*p+i+1 : ℕ) : ℚ)^2

private theorem harmonic_step (n : ℕ) :
    HarmonicDigit.harmonic (n+1) = HarmonicDigit.harmonic n + 1 / ((n+1 : ℕ) : ℚ)^2 := by
  unfold HarmonicDigit.harmonic
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]

private theorem harmonic_append (x r : ℕ) :
    HarmonicDigit.harmonic (x+r) = HarmonicDigit.harmonic x + ∑ i ∈ range r, 1 / ((x+i+1 : ℕ) : ℚ)^2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, harmonic_step, ih, sum_range_succ, add_assoc]

/-- Exact decomposition into the multiples of p and the disjoint unit-denominator blocks. -/
theorem split_complete_blocks (p t : ℕ) (hp : 0 < p) :
    HarmonicDigit.harmonic (t*p) = HarmonicDigit.harmonic t / (p : ℚ)^2 + ∑ k ∈ range t, chunk p k := by
  induction t with
  | zero => simp [HarmonicDigit.harmonic]
  | succ t ih =>
    have step : (t+1)*p = (t*p+(p-1))+1 := by rw [Nat.add_mul, one_mul]; omega
    have endpt : ((t*p+(p-1))+1 : ℕ) = (t+1)*p := step.symm
    rw [step, harmonic_step, harmonic_append, ih, harmonic_step, sum_range_succ, endpt]
    change HarmonicDigit.harmonic t / (p:ℚ)^2 + _ + chunk p t + 1 / (((t+1)*p : ℕ) : ℚ)^2 = _
    push_cast
    rw [mul_pow, ← div_div, add_div]
    ring

end OMA.HarmonicBlocks

end

section

/- Each complete block of reciprocal squares of units modulo p³ has the same
sum for every prime p > 5. -/

namespace OMA.HarmonicBlocks
open Finset

private theorem cubic_shift {p : ℕ} (hp : p.Prime) (k i : ℕ) (hi : i+1 < p) :
    (((k*p+i+1 : ℕ) : ZMod (p^3))⁻¹)^2 =
      (((i+1 : ℕ) : ZMod (p^3))⁻¹)^2 -
        2*((k*p : ℕ) : ZMod (p^3))*(((i+1 : ℕ) : ZMod (p^3))⁻¹)^3 +
        3*((k*p : ℕ) : ZMod (p^3))^2*(((i+1 : ℕ) : ZMod (p^3))⁻¹)^4 := by
  have hneg : ¬p ∣ i+1 := Nat.not_dvd_of_pos_of_lt (by omega) hi
  have hneg' : ¬p ∣ k*p+i+1 := by
    rwa [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_left p k)]
  let a : (ZMod (p^3))ˣ := ZMod.unitOfCoprime _ ((hp.coprime_iff_not_dvd.mpr hneg).symm.pow_right _)
  let b : (ZMod (p^3))ˣ := ZMod.unitOfCoprime _ ((hp.coprime_iff_not_dvd.mpr hneg').symm.pow_right _)
  let t : ZMod (p^3) := (k*p : ℕ)
  have ht : t^3 = 0 := by
    dsimp only [t]
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
    exact dvd_mul_left _ _
  have hb : (b : ZMod (p^3)) = (a : ZMod (p^3)) + t := by
    simp only [a,b,t,ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one]; ring
  have h := inverse_square_shift a b t hb ht
  simpa only [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime, a,b,t] using h

/-- Complete blocks give a k-independent element of Z/(p³). -/
theorem cubic_block_constant (p : ℕ) [Fact p.Prime] (hp : 5 < p) (k : ℕ) :
    (∑ i ∈ range (p-1), (((k*p+i+1 : ℕ) : ZMod (p^3))⁻¹)^2) =
      ∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^3))⁻¹)^2 := by
  have prime : p.Prime := Fact.out
  let C (m : ℕ) := ∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^3))⁻¹)^m
  have h3 : (p : ZMod (p^3)) * C 3 = 0 := prime_mul_full_inv_cube p hp
  have h4 : (p : ZMod (p^3))^2 * C 4 = 0 := prime_sq_mul_full_inv_fourth p hp
  calc
    _ = ∑ i ∈ range (p-1), ((((i+1 : ℕ) : ZMod (p^3))⁻¹)^2 -
        2*((k*p : ℕ) : ZMod (p^3))*(((i+1 : ℕ) : ZMod (p^3))⁻¹)^3 +
        3*((k*p : ℕ) : ZMod (p^3))^2*(((i+1 : ℕ) : ZMod (p^3))⁻¹)^4) := by
      apply sum_congr rfl
      intro i hi
      exact cubic_shift prime k i (by have := mem_range.mp hi; omega)
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      change C 2 - 2*((k*p : ℕ) : ZMod (p^3))*C 3 + 3*((k*p : ℕ) : ZMod (p^3))^2*C 4 = C 2
      push_cast
      linear_combination -2*(k : ZMod (p^3))*h3 + 3*(k : ZMod (p^3))^2*h4

end OMA.HarmonicBlocks

end

section

/- A rational congruence for the complete unit-denominator contribution to
the reciprocal-square harmonic sum at any multiple of p. -/

namespace OMA.HarmonicBlocks
open Finset HarmonicDigit

private theorem sum_rep_range {M : ℕ} (x : ℕ → ℚ) (z : ℕ → ZMod M) (n : ℕ)
    (h : ∀ i < n, Represents M (x i) (z i)) :
    Represents M (∑ i ∈ range n, x i) (∑ i ∈ range n, z i) := by
  induction n with
  | zero => exact ⟨0,1,one_ne_zero,by simp,by simp,by simp⟩
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

/-- Removing all multiples of p leaves a rational with residue equal to t
times the first complete unit block, modulo p³. No input valuation is needed. -/
theorem cubic_unit_part (p : ℕ) [Fact p.Prime] (hp : 5 < p) (t : ℕ) :
    Represents (p^3)
      (HarmonicDigit.harmonic (t*p) - HarmonicDigit.harmonic t / (p : ℚ)^2)
      ((t : ZMod (p^3)) * ∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^3))⁻¹)^2) := by
  let C : ZMod (p^3) := ∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^3))⁻¹)^2
  have prime : p.Prime := Fact.out
  rw [split_complete_blocks p t prime.pos, add_sub_cancel_left]
  change Represents (p^3)
    (∑ k ∈ range t, ∑ i ∈ range (p-1), (1 : ℚ)/((k*p+i+1 : ℕ) : ℚ)^2) ((t : ZMod (p^3))*C)
  rw [show (t : ZMod (p^3))*C = ∑ _k ∈ range t,C by simp]
  apply sum_rep_range
  intro k _
  change Represents _ _ (∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^3))⁻¹)^2)
  rw [← cubic_block_constant p hp k]
  apply sum_rep_range
  intro i hi
  exact inv_square_rep (by omega) (shift_coprime prime k i 3 (by omega))

/-- The full multiple inherits any known residue of its scaled prefix, with
the explicit unit-part correction. -/
theorem cubic_endpoint (p : ℕ) [Fact p.Prime] (hp : 5 < p) (t : ℕ) (b : ZMod (p^3))
    (h : Represents (p^3) (HarmonicDigit.harmonic t / (p : ℚ)^2) b) :
    Represents (p^3) (HarmonicDigit.harmonic (t*p))
      (b+(t : ZMod (p^3)) * ∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^3))⁻¹)^2) := by
  simpa only [add_sub_cancel] using h.add (cubic_unit_part p hp t)

end OMA.HarmonicBlocks

end

section

/- An explicit cubic residue for every child of a square-divisible prefix. -/

namespace OMA.A7406CubicDigit
/-- The scaled prefix has the residue used in the digit test. Since p already
divides its numerator, its reduced denominator is a unit at p. -/
private theorem scaled_prefix {p t : ℕ} (hp : p.Prime) (hs : p^2 ∣ OeisA7406.a t) :
    HarmonicDigit.Represents (p^3) (HarmonicDigit.harmonic t/(p:ℚ)^2)
      (((OeisA7406.a t / p^2 : ℕ) : ZMod (p^3)) *
        (((HarmonicDigit.harmonic t).den : ZMod (p^3))⁻¹)) := by
  let x := HarmonicDigit.harmonic t
  have hnum : p ∣ x.num.natAbs := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
  have hden : ¬p ∣ x.den := fun d => hp.not_dvd_one
    ((Nat.dvd_gcd hnum d).trans (by simp [x.reduced.gcd_eq_one]))
  have cop := (hp.coprime_iff_not_dvd.mpr hden).symm.pow_right 3
  have nx : 0 ≤ x := Finset.sum_nonneg fun _ _ => by positivity
  have hx : ((OeisA7406.a t : ℕ) : ℚ) = (x.num : ℚ) := by
    change (x.num.natAbs : ℚ) = (x.num : ℚ)
    calc
      _ = ((x.num.natAbs : ℤ) : ℚ) := by simp
      _ = _ := congrArg (fun a : ℤ => (a : ℚ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr nx))
  have hquot : ((OeisA7406.a t/p^2 : ℕ) : ℚ)*(p : ℚ)^2 = (x.num : ℚ) := by
    rw [← hx]
    exact_mod_cast Nat.div_mul_cancel hs
  refine ⟨OeisA7406.a t/p^2,x.den,x.den_ne_zero,cop,?_,?_⟩
  · calc
      x/(p : ℚ)^2 = ((x.num : ℚ)/x.den)/(p : ℚ)^2 :=
        congrArg (· / (p : ℚ)^2) x.num_div_den.symm
      _ = _ := by
        rw [← hquot]
        have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp [hpq]
  · change _ = (_ * (x.den : ZMod (p^3))⁻¹) * _
    rw [mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr cop), mul_one]

theorem exact_digit_formula : OMA.R_OeisA7406_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro p t r hp h31 _ht hr hs
  let : Fact p.Prime := ⟨hp⟩
  have hbase := HarmonicBlocks.cubic_endpoint p (by omega) t _ (scaled_prefix hp hs)
  exact HarmonicDigit.digit_dvd_iff hp hbase hr

end OMA.A7406CubicDigit

end

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R1_H1_R1.H3 := OMA.A7406CubicDigit.exact_digit_formula
