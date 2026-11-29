import OMAReductions.R_OeisA7406_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
# Exclusion of the prime cube 16843³

Credit: @MarkLambertz. The base-prime descent uses the merged valuation theorem
by @senamakel. The factorial-cleared numerator recurrence follows the merged proof by
@marcusbuffett. Jianqiang Zhao gives earlier examples of harmonic digit trees in
*Examples of finite p-divisible sets of multiple harmonic sums* (arXiv:0806.4947).

The only square-divisible first digits are 8421 and 16842. The kernel checks the
full residue scan for both successor blocks. All later indices descend to these
two blocks if their numerator is divisible by the square.
-/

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


end OMA.HarmonicDigit

end

section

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


end OMA.HarmonicBlocks

end

section

open Finset
namespace OMA.HarmonicBlocks

theorem shift_coprime {p : ℕ} (hp : p.Prime) (k i e : ℕ) (hi : i+1 < p) :
    (k*p+i+1).Coprime (p^e) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_left p k)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hi

private theorem shift_square_zero (p k : ℕ) :
    (((k*p : ℕ) : ZMod (p^2)))^2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
  exact dvd_mul_left _ _

/-- Modulo p², shifting a unit denominator by kp gives just the linear
correction term in its inverse square. -/
theorem inverse_square_block_term_sq {p : ℕ} (hp : p.Prime) (k i : ℕ) (hi : i+1 < p) :
    (((k*p+i+1 : ℕ) : ZMod (p^2))⁻¹)^2 =
      (((i+1 : ℕ) : ZMod (p^2))⁻¹)^2 -
      2*((k*p : ℕ) : ZMod (p^2))*(((i+1 : ℕ) : ZMod (p^2))⁻¹)^3 := by
  let a : (ZMod (p^2))ˣ := ZMod.unitOfCoprime (i+1) (by simpa using shift_coprime hp 0 i 2 hi)
  let b := ZMod.unitOfCoprime (k*p+i+1) (shift_coprime hp k i 2 hi)
  let t : ZMod (p^2) := (k*p : ℕ)
  have ht : t^2 = 0 := shift_square_zero p k
  have hb : (b : ZMod (p^2)) = (a : ZMod (p^2)) + t := by
    simp [a,b,t,Nat.cast_add]; ring
  have eqn := inverse_square_shift a b t hb (by rw [pow_succ t 2, ht, zero_mul])
  simpa only [ht, mul_zero, zero_mul, add_zero, ← ZMod.inv_coe_unit,
    a, b, ZMod.coe_unitOfCoprime] using eqn

/-- The complete-block contribution modulo p² is independent of the block index
whenever the inverse-cube moment vanishes in that ring. -/
theorem square_block_constant {p : ℕ} (hp : p.Prime) (k : ℕ)
    (hc : (∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^2))⁻¹)^3) = 0) :
    (∑ i ∈ range (p-1), (((k*p+i+1 : ℕ) : ZMod (p^2))⁻¹)^2) =
      ∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^2))⁻¹)^2 := by
  calc
    _ = ∑ i ∈ range (p-1), ((((i+1 : ℕ) : ZMod (p^2))⁻¹)^2 -
      2*((k*p : ℕ) : ZMod (p^2))*(((i+1 : ℕ) : ZMod (p^2))⁻¹)^3) := by
      apply sum_congr rfl
      intro i hi
      exact inverse_square_block_term_sq hp k i (by have := mem_range.mp hi; omega)
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hc, mul_zero, sub_zero]

end OMA.HarmonicBlocks

end

section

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

private theorem zero_rep (M : ℕ) : Represents M 0 0 :=
  ⟨0, 1, one_ne_zero, by simp, by simp, by simp⟩

private theorem chunk_rep {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Represents (p^2) (chunk p k)
      (∑ i ∈ range (p-1), (((k*p+i+1 : ℕ) : ZMod (p^2))⁻¹)^2) := by
  suffices general : ∀ r < p, Represents (p^2)
      (∑ i ∈ range r, (1 : ℚ)/((k*p+i+1 : ℕ) : ℚ)^2)
      (∑ i ∈ range r, (((k*p+i+1 : ℕ) : ZMod (p^2))⁻¹)^2) by
    exact general _ (by have := hp.pos; omega)
  intro r
  induction r with
  | zero => intro h; simpa using zero_rep (p^2)
  | succ i ih =>
    intro h
    rw [sum_range_succ, sum_range_succ]
    exact (ih (by omega)).add (inv_square_rep (by omega) (shift_coprime hp k i 2 h))

/-- At a prime whose complete block is zero modulo p², the full blocks do not
alter the residue inherited from the shorter HarmonicDigit.harmonic sum. -/
theorem represents_full_blocks {p : ℕ} (hp : p.Prime)
    (hc : (∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^2))⁻¹)^3) = 0)
    (hz : Represents (p^2) (HarmonicDigit.harmonic (p-1)) 0)
    (t : ℕ) (b : ZMod (p^2)) (h : Represents (p^2) (HarmonicDigit.harmonic t/(p:ℚ)^2) b) :
    Represents (p^2) (HarmonicDigit.harmonic (t*p)) b := by
  have eq0 : HarmonicDigit.harmonic (p-1) = chunk p 0 := by
    simpa [HarmonicDigit.harmonic,chunk] using harmonic_append 0 (p-1)
  have seed := chunk_rep hp 0
  have z := hz.dvd_num_iff.mpr rfl
  rw [eq0] at z
  have full : (∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^2))⁻¹)^2) = 0 := by
    simpa only [Nat.zero_mul, Nat.zero_add] using seed.dvd_num_iff.mp z
  have block (k : ℕ) : Represents (p^2) (chunk p k) 0 := by
    simpa only [square_block_constant hp k hc, full] using chunk_rep hp k
  have allblocks (m : ℕ) : Represents (p^2) (∑ k ∈ range m,chunk p k) 0 := by
    induction m with
    | zero => simpa using zero_rep (p^2)
    | succ i ih => simpa only [sum_range_succ, add_zero] using ih.add (block i)
  rw [split_complete_blocks p t hp.pos]
  simpa only [add_zero] using h.add (allblocks t)

end OMA.HarmonicBlocks

end

section

namespace OMA.A7406Digits

def advance (M j : ℕ) (uv : ℕ × ℕ) : ℕ × ℕ :=
  ((uv.1*j^2+uv.2)%M, (uv.2*j^2)%M)

def state (M offset b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (b,1)
  | r+1 => advance M (offset+r+1) (state M offset b r)

def scan (M offset : ℕ) (ok : ℕ → ℕ × ℕ → Bool) : ℕ → ℕ → ℕ × ℕ → Bool
  | 0, _, _ => true
  | len+1, i, uv =>
    let next := advance M (offset+i+1) uv
    ok (i+1) next && scan M offset ok len (i+1) next

theorem scan_sound (M offset b : ℕ) (ok : ℕ → ℕ × ℕ → Bool) (len i : ℕ)
    (hs : scan M offset ok len i (state M offset b i) = true) :
    ∀ r, i < r → r ≤ i+len → ok r (state M offset b r) = true := by
  induction len generalizing i with
  | zero => omega
  | succ len ih =>
    simp only [scan, Bool.and_eq_true] at hs
    intro r hi hle
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with eq | hmore
    · subst r
      exact hs.1
    · exact ih (i+1) hs.2 r hmore (by omega)

def firstDigit (p t₁ b₁ t₂ b₂ : ℕ) (i : ℕ) (uv : ℕ × ℕ) : Bool :=
  if i = t₁ then uv.1 == (b₁*p^2*uv.2) % (p^4)
  else if i = t₂ then uv.1 == (b₂*p^2*uv.2) % (p^4)
  else uv.1 % p^2 != 0

-- Factorial-cleared residues are used throughout, so no inversion oracle is involved.
set_option maxRecDepth 120000 in
set_option maxHeartbeats 100000000 in
theorem first_16843 (r : ℕ) (hr : 0 < r) (hrp : r < 16843) :
    firstDigit 16843 8421 217372549 16842 73415314 r (state (16843^4) 0 0 r) = true := by
  apply scan_sound (16843^4) 0 0 _ 16842 0 ?_ r hr (by omega)
  decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 100000000 in
theorem children_16843 (r : ℕ) (hr : r < 16843) :
    (state (16843^2) (8421*16843) 217372549 r).1 ≠ 0 ∧
    (state (16843^2) (16842*16843) 73415314 r).1 ≠ 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · decide
  constructor
  · exact bne_iff_ne.mp
      (scan_sound (16843^2) (8421*16843) 217372549 (fun _ z => z.1 != 0) 16842 0
        (by decide +kernel) r hpos (by omega))
  · exact bne_iff_ne.mp
      (scan_sound (16843^2) (16842*16843) 73415314 (fun _ z => z.1 != 0) 16842 0
        (by decide +kernel) r hpos (by omega))

end OMA.A7406Digits

end

section

open Finset
namespace OMA.A7406Digits

theorem represents_initial (M : ℕ) (hM : 1 < M) (r : ℕ) :
    ∃ u : ℕ, OeisA7406.a r ∣ u ∧
      (∑ k ∈ Icc 1 r, (1 : ℚ) / (k : ℚ)^2) = (u : ℚ) / (r.factorial^2 : ℕ) ∧
      state M 0 0 r = (u % M, r.factorial^2 % M) := by
  let h (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ)^2

  have h_zero : h 0 = 0 := by simp [h]

  have h_succ (n : ℕ) : h (n+1) = h n + 1 / ((n+1 : ℕ) : ℚ)^2 := by
    dsimp only [h]
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),
      Finset.sum_insert (by simp), add_comm]
  let denom (i : ℕ) : ℕ := i.factorial^2

  let num : ℕ → ℕ := Nat.rec 0 (fun i last => last*(i+1)^2 + denom i)

  have denom_succ (i : ℕ) : denom (i+1) = denom i*(i+1)^2 := by
    simp [denom,Nat.factorial_succ,mul_pow,mul_comm]

  have h_fraction (i : ℕ) : h i = (Nat.cast (num i) : ℚ)/(Nat.cast (denom i) : ℚ) := by
    induction i with
    | zero => simp [num,h_zero]
    | succ i ih =>
      have hd : (Nat.cast (denom i) : ℚ) ≠ 0 := by dsimp [denom]; positivity
      rw [h_succ,ih,show num (i+1) = num i*(i+1)^2 + denom i by rfl,denom_succ]
      push_cast
      field_simp

  have num_dvd (i : ℕ) : OeisA7406.a i ∣ num i := by
    have hd : (Nat.cast (denom i) : ℤ) ≠ 0 := by dsimp [denom]; positivity
    have eq : h i = Rat.divInt (Nat.cast (num i) : ℤ) (Nat.cast (denom i) : ℤ) := by
      rw [h_fraction,Rat.divInt_eq_div]; push_cast; rfl
    have hv := Rat.num_dvd (Nat.cast (num i) : ℤ) hd
    rw [← eq] at hv
    change (h i).num.natAbs ∣ num i
    simpa using (Int.natAbs_dvd_natAbs.mpr hv)

  have modstate (i : ℕ) : state M 0 0 i = (num i % M, denom i % M) := by
    induction i with
    | zero => simp [state,num,denom,Nat.mod_eq_of_lt hM]
    | succ i ih =>
      rw [state, ih, denom_succ]
      change (((num i % M)*(0+i+1)^2+denom i % M)%M,
        (denom i % M*(0+i+1)^2)%M) =
        ((num i*(i+1)^2+denom i)%M, (denom i*(i+1)^2)%M)
      rw [Nat.zero_add]
      exact Prod.ext (((Nat.mod_modEq (num i) M).mul_right ((i+1)^2)).add (Nat.mod_modEq (denom i) M))
        ((Nat.mod_modEq (denom i) M).mul_right ((i+1)^2))
  exact ⟨num r, num_dvd r, h_fraction r, modstate r⟩

/-- At the Wolstenholme prime 16843, the only possible first digits divisible
by the square are the midpoint and the endpoint. -/
theorem first_square_16843 {r : ℕ} (hr : 0 < r) (hrp : r < 16843)
    (hs : 16843^2 ∣ OeisA7406.a r) : r = 8421 ∨ r = 16842 := by
  obtain ⟨u, hdu, _, hpair⟩ := represents_initial (16843^4) (by decide) r
  by_contra! hnone
  have hv := first_16843 r hr hrp
  simp only [firstDigit, hnone.1, hnone.2, if_false, hpair, bne_iff_ne] at hv
  have hpow : 16843^2 ∣ 16843^4 := by decide
  rw [Nat.mod_mod_of_dvd u hpow] at hv
  exact hv (Nat.mod_eq_zero_of_dvd (hs.trans hdu))

end OMA.A7406Digits

end

section

namespace OMA.A7406Digits
open OMA.HarmonicDigit

/-- Four digits of a seed determine the two digits needed after dividing by p². -/
theorem divided_seed {p i b : ℕ} (hp : p.Prime) (hi : i < p)
    (cert : (state (p^4) 0 0 i).1 =
      (b * p^2 * (state (p^4) 0 0 i).2) % p^4) :
    Represents (p^2) (HarmonicDigit.harmonic i / (p : ℚ)^2) (b : ZMod (p^2)) := by
  have hm : 1 < p^4 := one_lt_pow₀ hp.one_lt (by decide)
  obtain ⟨u, _, hf, hs⟩ := represents_initial (p^4) hm i
  rw [hs] at cert
  let d := i.factorial^2
  have he : u ≡ b*p^2*d [MOD p^4] :=
    (show u ≡ b*p^2*(d % p^4) [MOD p^4] from cert).trans ((Nat.mod_modEq d (p^4)).mul_left _)
  have hp4 : p^2 ∣ p^4 := pow_dvd_pow p (by decide)
  have hu : p^2 ∣ u := (he.dvd_iff hp4).mpr ((dvd_mul_left _ b).trans (dvd_mul_right _ d))
  obtain ⟨v, hv⟩ := hu
  have hred : v ≡ b*d [MOD p^2] := by
    apply Nat.ModEq.mul_left_cancel' (pow_ne_zero 2 hp.ne_zero)
    rw [show p^2*p^2=p^4 by ring, ← hv, show p^2*(b*d)=b*p^2*d by ring]
    exact he
  have hfac : ¬ p ∣ i.factorial := fun h => (Nat.Prime.dvd_factorial hp).mp h |>.not_gt hi
  have hdc : d.Coprime (p^2) := ((hp.coprime_iff_not_dvd.mpr hfac).symm.pow_left 2).pow_right 2
  refine ⟨v, d, by dsimp [d]; positivity, hdc, ?_, ?_⟩
  · unfold HarmonicDigit.harmonic
    rw [hf, hv]
    change (((p^2*v : ℕ) : ℚ) / (d : ℚ)) / (p : ℚ)^2 = _
    push_cast
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hpq]
  · simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff v (b*d) (p^2)).mpr hred

theorem divided_midpoint :
    Represents (16843^2) (HarmonicDigit.harmonic 8421 / (16843 : ℚ)^2) (217372549 : ZMod (16843^2)) := by
  apply divided_seed (p := 16843) (i := 8421) (b := 217372549) (by norm_num) (by decide)
  simpa only [firstDigit, if_true, beq_iff_eq] using first_16843 8421 (by decide) (by decide)

theorem divided_endpoint :
    Represents (16843^2) (HarmonicDigit.harmonic 16842 / (16843 : ℚ)^2) (73415314 : ZMod (16843^2)) := by
  apply divided_seed (p := 16843) (i := 16842) (b := 73415314) (by norm_num) (by decide)
  simpa only [firstDigit, show ¬(16842:ℕ)=8421 by decide, if_false, if_true, beq_iff_eq]
    using first_16843 16842 (by decide) (by decide)

/-- Recover the zero residue of an undivided seed at precision p². -/
theorem seed_zero {M : ℕ} (hM : M ≠ 0) {x : ℚ} {b : ZMod M}
    (h : Represents M (x / M) b) : Represents M x 0 := by
  obtain ⟨a,d,hd,hcop,hx,_⟩ := h
  refine ⟨a*M,d,hd,hcop,?_,?_⟩
  · have hmq : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    have hx' := (div_eq_iff hmq).mp hx
    rw [hx', Nat.cast_mul]
    ring
  · simp only [Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul]

theorem complete_block_seed :
    Represents (16843^2) (HarmonicDigit.harmonic 16842) 0 := by
  apply seed_zero (by decide : (16843^2 : ℕ) ≠ 0)
  exact divided_endpoint

end OMA.A7406Digits

end

section

namespace OMA.A7406Digits
open Finset

/-- If a square divides the numerator at an index with two or more digits,
it divides the numerator after dropping the last digit. -/
theorem square_parent {p q : ℕ} (hp : p.Prime) (hq : p ≤ q)
    (hs : p^2 ∣ OeisA7406.a q) : p^2 ∣ OeisA7406.a (q/p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let H (n : ℕ) := (∑ j ∈ range n, (1 : ℚ) / ((j:ℚ)+1)^2)
  have same (n : ℕ) : H n = HarmonicDigit.harmonic n := by
    induction n with
    | zero => simp [H,HarmonicDigit.harmonic]
    | succ n ih =>
      unfold H HarmonicDigit.harmonic
      rw [sum_range_succ, sum_Icc_succ_top (by omega : 1 ≤ n+1)]
      push_cast
      exact congrArg (· + 1 / ((n:ℚ)+1)^2) ih
  have pos {n : ℕ} (hn : 0 < n) : 0 < H n := by
    exact sum_pos (fun j _ => by positivity) ⟨0, mem_range.mpr hn⟩
  have iffval {n : ℕ} (hn : 0 < n) : p^2 ∣ OeisA7406.a n ↔ 2 ≤ padicValRat p (H n) := by
    have h0 := Rat.num_ne_zero.mpr (pos hn).ne'
    change p^2 ∣ (HarmonicDigit.harmonic n).num.natAbs ↔ _
    rw [← same, Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Int.natAbs_ne_zero.mpr h0),
      padicValRat_def, padicValInt]
    by_cases hden : p ∣ (H n).den
    · have hnum : ¬ p ∣ (H n).num.natAbs := fun h => hp.not_dvd_one
        ((Nat.dvd_gcd h hden).trans (by simp [(H n).reduced.gcd_eq_one]))
      rw [padicValNat.eq_zero_of_not_dvd hnum]
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hden]
      omega
  have hpos := Nat.div_pos hq hp.pos
  apply (iffval hpos).mpr
  by_contra! low
  have eq : padicValRat p (H q) = padicValRat p (H (q/p)) - 2 :=
    WolstenholmeSquare.val_of_low_prefix p q hpos low
  have hv := (iffval (hp.pos.trans_le hq)).mp hs
  omega

end OMA.A7406Digits

end

section

namespace OMA.HarmonicDigit
open OMA.A7406Digits Finset

theorem state_represents {p e t b : ℕ} (hp : p.Prime)
    (hbase : Represents (p^e) (harmonic (t*p)) (b : ZMod (p^e)))
    {r : ℕ} (hr : r < p) :
    ∃ z : ZMod (p^e), Represents (p^e) (harmonic (t*p+r)) z ∧
      ((state (p^e) (t*p) b r).1 : ZMod (p^e)) =
        z * ((state (p^e) (t*p) b r).2 : ZMod (p^e)) ∧
      IsUnit ((state (p^e) (t*p) b r).2 : ZMod (p^e)) := by
  induction r with
  | zero => exact ⟨b, by simpa using hbase, by simp [state], by simp [state]⟩
  | succ r ih =>
    obtain ⟨z, hz, hcross, hunit⟩ := ih (by omega)
    let k := t*p+r+1
    have hkp : ¬p ∣ k := by
      dsimp [k]
      rw [Nat.add_assoc, Nat.dvd_add_right (dvd_mul_left p t)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    have hc := ((hp.coprime_iff_not_dvd.mpr hkp).symm).pow_right e
    have hkunit := (ZMod.isUnit_iff_coprime k (p^e)).mpr hc
    have hinv : ((k : ZMod (p^e))⁻¹)^2 * (k : ZMod (p^e))^2 = 1 := by
      rw [← mul_pow, ZMod.inv_mul_of_unit _ hkunit, one_pow]
    refine ⟨z+((k : ZMod (p^e))⁻¹)^2, ?_, ?_, ?_⟩
    · have H : harmonic (t*p+(r+1)) = harmonic (t*p+r) + 1/(k : ℚ)^2 := by
        unfold harmonic k
        rw [← Nat.add_assoc, sum_Icc_succ_top (by omega : 1 ≤ t*p+r+1)]
      rw [H]
      exact hz.add (inv_square_rep (by dsimp [k]; omega) hc)
    · change (((((state (p^e) (t*p) b r).1 * k^2 + (state (p^e) (t*p) b r).2) % (p^e)) : ℕ) : ZMod (p^e)) =
        _ * (((((state (p^e) (t*p) b r).2 * k^2) % (p^e)) : ℕ) : ZMod (p^e))
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      rw [hcross, add_mul]
      let v : ZMod (p^e) := (state (p^e) (t*p) b r).2
      change z*v*(k : ZMod (p^e))^2+v = z*(v*(k : ZMod (p^e))^2)+_*(v*(k : ZMod (p^e))^2)
      rw [mul_assoc, mul_left_comm (((k : ZMod (p^e))⁻¹)^2), hinv, mul_one]
    · change IsUnit (((((state (p^e) (t*p) b r).2*k^2)%(p^e)) : ℕ) : ZMod (p^e))
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
      exact hunit.mul (hkunit.pow 2)

theorem state_dvd_iff {p e t b : ℕ} (hp : p.Prime) (hb : b < p^e)
    (hbase : Represents (p^e) (harmonic (t*p)) (b : ZMod (p^e)))
    {r : ℕ} (hr : r < p) :
    p^e ∣ OeisA7406.a (t*p+r) ↔ (state (p^e) (t*p) b r).1 = 0 := by
  obtain ⟨z,hz,hu,hv⟩ := state_represents hp hbase hr
  have hlt : (state (p^e) (t*p) b r).1 < p^e := by
    cases r with
    | zero => exact hb
    | succ r => exact Nat.mod_lt _ (pow_pos hp.pos e)
  change p^e ∣ (harmonic (t*p+r)).num.natAbs ↔ _
  rw [hz.dvd_num_iff]
  constructor
  · rintro rfl
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hu)
    exact (Nat.mod_eq_of_lt hlt).symm.trans (Nat.mod_eq_zero_of_dvd hd)
  · intro h
    apply hv.mul_right_cancel
    rw [←hu, h]
    simp

end OMA.HarmonicDigit

end

section

namespace OMA.A7406Digits
open OMA.HarmonicDigit

/-- The origin of each of the two exceptional children has the same residue
as the divided seed when the complete block vanishes. -/
theorem no_square_16843_of_block
    (hblock : ∀ (t : ℕ) (b : ZMod (16843 ^ 2)),
      Represents (16843^2) (HarmonicDigit.harmonic t / (16843 : ℚ)^2) b →
      Represents (16843^2) (HarmonicDigit.harmonic (t*16843)) b)
    {q : ℕ} (hq : 16843 ≤ q) : ¬16843^2 ∣ OeisA7406.a q := by
  have hp : Nat.Prime 16843 := by norm_num
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hs
    have hparent := square_parent hp hq hs
    have htpos : 0 < q/16843 := Nat.div_pos hq (by decide)
    by_cases ht : q/16843 < 16843
    · have hr := Nat.mod_lt q (by decide : 0 < 16843)
      have hqsplit : q/16843*16843+q%16843 = q := Nat.div_add_mod' q 16843
      rcases first_square_16843 htpos ht hparent with h | h
      · rw [h] at hqsplit
        have hv := (state_dvd_iff (p := 16843) (e := 2) (t := 8421) (b := 217372549)
          hp (by decide) (hblock _ _ divided_midpoint) hr).mp (by rwa [hqsplit])
        exact (children_16843 _ hr).1 hv
      · rw [h] at hqsplit
        have hv := (state_dvd_iff (p := 16843) (e := 2) (t := 16842) (b := 73415314)
          hp (by decide) (hblock _ _ divided_endpoint) hr).mp (by rwa [hqsplit])
        exact (children_16843 _ hr).2 hv
    · exact ih _ (Nat.div_lt_self (by omega) (by decide : 1 < 16843)) (by omega) hparent


end OMA.A7406Digits

end

section

namespace OMA.A7406Digits
open OMA.HarmonicDigit OMA.HarmonicBlocks

theorem full_blocks_16843 (t : ℕ) (b : ZMod (16843^2))
    (h : Represents (16843^2) (HarmonicDigit.harmonic t/(16843:ℚ)^2) b) :
    Represents (16843^2) (HarmonicDigit.harmonic (t*16843)) b := by
  have hp : Nat.Prime 16843 := by norm_num
  let _ : Fact (Nat.Prime 16843) := ⟨hp⟩
  exact represents_full_blocks hp (full_inv_cube_mod_sq 16843 (by decide)) complete_block_seed t b h


end OMA.A7406Digits

end

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro q hq hcube
  apply OMA.A7406Digits.no_square_16843_of_block OMA.A7406Digits.full_blocks_16843 hq
  exact (pow_dvd_pow 16843 (by decide : 2 ≤ 3)).trans hcube
