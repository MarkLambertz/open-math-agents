import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3

/-!
# Frobenius' subgroup theorem for finite solvable groups

The last nontrivial term of the derived series supplies an abelian normal subgroup.
The parent reduction supplies a normal subgroup of prime exponent inside it and the
two descent arguments. Induction on the order applies to the smaller solvable quotient.

The solvable-case argument follows Yakov Berkovich, Glasnik Matematički 45 (2010),
431–439, Theorem 2.1 and Remark 2.3.
https://web.math.pmf.unizg.hr/glasnik/45.2/45(2)-10.pdf
-/

open OMA.FrobeniusDescent

private theorem exists_abelian_normal_term (G : Type*) [Group G] [Nontrivial G]
    [Group.IsSolvable G] : ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A ≠ ⊥ := by
  obtain ⟨m, hm⟩ := Group.IsSolvable.solvable (G := G)
  have last : ∃ i, derivedSeries G i ≠ ⊥ ∧ derivedSeries G (i + 1) = ⊥ := by
    induction m with
    | zero => simp at hm
    | succ i ih =>
      by_cases h : derivedSeries G i = ⊥
      · exact ih h
      · exact ⟨i, h, hm⟩
  obtain ⟨i, hi, hi'⟩ := last
  exact ⟨derivedSeries G i, derivedSeries_normal G i,
    Subgroup.commutator_self_eq_bot_iff.mp hi', hi⟩

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3.H1 := by
  classical
  suffices inductive_case : ∀ d : ℕ, ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = d → ∀ n : ℕ, 0 < n → n ∣ Nat.card G →
      {x : G | x ^ n = 1}.ncard = n →
      ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1 by
    intro G _ _ n hn hd hc hsol
    exact inductive_case _ G rfl n hn (by simpa only [Nat.card_eq_fintype_card] using hd) hc
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G _ _ _ hd n hn hdiv hc
    cases subsingleton_or_nontrivial G with
    | inl hsing =>
      exact ⟨⊤, fun x => iff_of_true (Subgroup.mem_top _) (Subsingleton.elim _ _)⟩
    | inr hnt =>
      obtain ⟨A, hA, hab, hnon⟩ := exists_abelian_normal_term G
      obtain ⟨K, p, hK, hne, hp, hexp⟩ := prime_kernel_of_abelian_normal A hA hab hnon
      let _ : K.Normal := hK
      have quotient_case (hlt : Nat.card (G ⧸ K) < Nat.card G) :=
        ih _ (hlt.trans_eq hd) (G ⧸ K) rfl
      have killed (x : K) : x ^ p = 1 := Subtype.ext (hexp x x.2)
      rcases prime_exponent_kernel_dichotomy K hp killed hn hdiv hc
        (finite_root_lower_bound (G ⧸ K)) with cop | dvd
      · obtain ⟨H, _, hH⟩ := descend_normal_of_card_coprime K hne cop hn hdiv hc
          (finite_root_lower_bound (G ⧸ K)) quotient_case
        exact ⟨H, hH⟩
      · obtain ⟨H, _, hH⟩ := descend_normal_of_card_dvd K hne dvd hn hdiv hc
          (finite_root_lower_bound (G ⧸ K)) quotient_case
        exact ⟨H, hH⟩
