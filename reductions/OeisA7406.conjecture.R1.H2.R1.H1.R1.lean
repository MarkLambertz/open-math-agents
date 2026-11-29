import OMAReductions.R_OeisA7406_conjecture_R1_H2_R1

/-! Split off the exceptional prime 16843 and reduce the remaining primes
to explicit modular tests attached to square-divisible shorter prefixes. -/

-- Credit: @MarkLambertz
-- The parent valuation pruning theorem is due to @senamakel.

open Finset
namespace OMA.R_OeisA7406_conjecture_R1_H2_R1_H1_R1

/-- The cube exclusion for the exceptional Wolstenholme prime 16843. -/
def H1 : Prop :=
  ∀ q : ℕ, 16843 ≤ q → ¬ 16843^3 ∣ OeisA7406.a q

/-- At every square-divisible shorter prefix, none of the finitely many base-p
digits has the forbidden residue modulo p³. -/
def H2 : Prop :=
  ∀ p t r : ℕ, p.Prime → 31 < p → p ≠ 16843 → 0 < t → r < p →
    p^2 ∣ OeisA7406.a t →
    ((OeisA7406.a t / p^2 : ℕ) : ZMod (p^3)) *
        (((∑ k ∈ Icc 1 t, (1 : ℚ)/(k : ℚ)^2).den : ZMod (p^3))⁻¹) +
      (t : ZMod (p^3)) * (∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^3))⁻¹)^2) +
      (∑ i ∈ range r, (((t*p+i+1 : ℕ) : ZMod (p^3))⁻¹)^2) ≠ 0

/-- The digit formula for the numerator, including the complete-block correction
modulo p³, at every prime above 31 and every square-divisible parent. -/
def H3 : Prop :=
  ∀ p t r : ℕ, p.Prime → 31 < p → 0 < t → r < p → p^2 ∣ OeisA7406.a t →
    (p^3 ∣ OeisA7406.a (t*p+r) ↔
    ((OeisA7406.a t / p^2 : ℕ) : ZMod (p^3)) *
        (((∑ k ∈ Icc 1 t, (1 : ℚ)/(k : ℚ)^2).den : ZMod (p^3))⁻¹) +
      (t : ZMod (p^3)) * (∑ i ∈ range (p-1), (((i+1 : ℕ) : ZMod (p^3))⁻¹)^2) +
      (∑ i ∈ range r, (((t*p+i+1 : ℕ) : ZMod (p^3))⁻¹)^2) = 0)

/-- If a square divides the numerator at an index with two or more digits,
it divides the numerator after dropping the last digit. -/
private theorem square_parent {p q : ℕ} (hp : p.Prime) (hq : p ≤ q)
    (hs : p^2 ∣ OeisA7406.a q) : p^2 ∣ OeisA7406.a (q/p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let H (n : ℕ) := (∑ j ∈ range n, (1 : ℚ) / ((j:ℚ)+1)^2)
  let S (n : ℕ) := ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ)^2
  have same (n : ℕ) : H n = S n := by
    induction n with
    | zero => simp [H,S]
    | succ n ih =>
      unfold H S
      rw [sum_range_succ, sum_Icc_succ_top (by omega : 1 ≤ n+1)]
      push_cast
      exact congrArg (· + 1 / ((n:ℚ)+1)^2) ih
  have pos {n : ℕ} (hn : 0 < n) : 0 < H n := by
    exact sum_pos (fun j _ => by positivity) ⟨0, mem_range.mpr hn⟩
  have iffval {n : ℕ} (hn : 0 < n) : p^2 ∣ OeisA7406.a n ↔ 2 ≤ padicValRat p (H n) := by
    have h0 := Rat.num_ne_zero.mpr (pos hn).ne'
    change p^2 ∣ (S n).num.natAbs ↔ _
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

theorem main : H1 → H2 → H3 → OMA.R_OeisA7406_conjecture_R1_H2_R1.H1 := by
  intro hspecial hresidue heval p q hp h31 hq hcube
  by_cases hex : p = 16843
  · subst p
    exact hspecial q hq hcube
  let t := q/p
  let r := q%p
  have ht : 0 < t := Nat.div_pos hq hp.pos
  have hr : r < p := Nat.mod_lt q hp.pos
  have hsplit : t*p+r = q := Nat.div_add_mod' q p
  have hs : p^2 ∣ OeisA7406.a t := square_parent hp hq
    ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans hcube)
  exact hresidue p t r hp h31 hex ht hr hs
    ((heval p t r hp h31 ht hr hs).mp (by rwa [hsplit]))

end OMA.R_OeisA7406_conjecture_R1_H2_R1_H1_R1
