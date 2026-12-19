import Target

private lemma card_image_lt_of_card_lt {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) (h : s.card < Fintype.card β) :
    ∃ b : β, ∀ a ∈ s, f a ≠ b := by
  by_contra hall
  push_neg at hall
  have hsub : (Finset.univ : Finset β) ⊆ s.image f := by
    intro b _
    obtain ⟨a, ha, rfl⟩ := hall b
    exact Finset.mem_image_of_mem f ha
  have hle : Fintype.card β ≤ (s.image f).card := by
    simpa [Finset.card_univ] using Finset.card_le_card hsub
  exact absurd (hle.trans Finset.card_image_le) (not_le.mpr h)

private lemma exists_ne_zero_ker_of_lt {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (h : Module.finrank ℂ W < Module.finrank ℂ V) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  have hker : 0 < Module.finrank ℂ (LinearMap.ker f) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hrle : Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ W :=
      Submodule.finrank_le _
    omega
  have hnt : Nontrivial (LinearMap.ker f) :=
    Module.nontrivial_of_finrank_pos hker
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : LinearMap.ker f)
  refine ⟨v, ?_, hv⟩
  intro hv0
  apply hne
  ext
  exact hv0

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro d2 d3 hd2 hd23
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let s : ℕ := if 2 * d2 ≤ d3 then d2 else d3 - d2
  have hs_pos : 1 ≤ s := by
    dsimp [s]
    split_ifs <;> omega
  have hs_le_d2 : s ≤ d2 := by
    dsimp [s]
    split_ifs <;> omega
  have hs_add_le : s + d2 ≤ d3 := by
    dsimp [s]
    split_ifs <;> omega
  let v : (Fin 2 × Fin d2 × Fin d3) → ℂ := fun p =>
    if p.1 = 0 then (if p.2.2.val = p.2.1.val then 1 else 0)
    else (if p.2.2.val = s + p.2.1.val then 1 else 0)
  have hv_card :
      (Finset.univ.filter (fun p : Fin 2 × Fin d2 × Fin d3 => v p ≠ 0)).card = 2 * d2 := by
    let g : Fin 2 × Fin d2 → Fin 2 × Fin d2 × Fin d3 := fun ij =>
      (ij.1, ij.2,
        if ij.1 = 0 then ⟨ij.2.val, lt_trans ij.2.isLt hd23⟩
        else ⟨s + ij.2.val, by have := ij.2.isLt; omega⟩)
    have hEq :
        Finset.univ.filter (fun p : Fin 2 × Fin d2 × Fin d3 => v p ≠ 0) =
          Finset.univ.image g := by
      ext ⟨i, j, k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hne
        refine ⟨(i, j), ?_⟩
        dsimp [v, g] at hne ⊢
        by_cases hi : i = 0
        · subst hi
          simp only [↓reduceIte] at hne ⊢
          have hkj : k.val = j.val := by
            by_contra h
            simp [h] at hne
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext hkj.symm))
        · simp only [hi, ↓reduceIte] at hne ⊢
          have hkj : k.val = s + j.val := by
            by_contra h
            simp [h] at hne
          exact Prod.ext rfl (Prod.ext rfl (Fin.ext hkj.symm))
      · rintro ⟨⟨i', j'⟩, h⟩
        dsimp [g] at h
        have hi' : i' = i := (Prod.mk.inj h).1
        have hj' : j' = j := (Prod.mk.inj (Prod.mk.inj h).2).1
        have hk' := (Prod.mk.inj (Prod.mk.inj h).2).2
        subst hi' hj'
        dsimp [v]
        by_cases hi : i' = 0
        · subst hi
          simp only [↓reduceIte] at hk' ⊢
          rw [← hk']
          simp
        · simp only [hi, ↓reduceIte] at hk' ⊢
          rw [← hk']
          simp
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
      dsimp [g] at h
      exact Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
  have hv_n1 :
      Module.finrank ℂ (LinearMap.ker
        (LinearMap.pi fun (jk : Fin d2 × Fin d3) =>
          Finset.univ.sum fun i : Fin 2 =>
            v (i, jk.1, jk.2) • (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    funext i
    fin_cases i
    · have h0 := congrFun hx (⟨0, by omega⟩, ⟨0, by omega⟩)
      simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.zero_apply, Fin.sum_univ_two, v, ↓reduceIte, h10] at h0
      have hs0 : (0 : ℕ) ≠ s := by omega
      simpa [hs0] using h0
    · have h1 := congrFun hx (⟨0, by omega⟩, ⟨s, by omega⟩)
      simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.zero_apply, Fin.sum_univ_two, v, ↓reduceIte, h10] at h1
      have hs0 : s ≠ 0 := by omega
      simpa [hs0] using h1
  have hv_n2 :
      Module.finrank ℂ (LinearMap.ker
        (LinearMap.pi fun (ik : Fin 2 × Fin d3) =>
          Finset.univ.sum fun j : Fin d2 =>
            v (ik.1, j, ik.2) • (LinearMap.proj j : (Fin d2 → ℂ) →ₗ[ℂ] ℂ))) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    funext j
    have hj := congrFun hx (0, ⟨j.val, lt_trans j.isLt hd23⟩)
    simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, Pi.zero_apply, v, ↓reduceIte] at hj
    have hsum :
        (∑ j' : Fin d2, (if j.val = j'.val then (1 : ℂ) else 0) • x j') = x j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne
        have : j.val ≠ j'.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum] at hj
    exact hj
  have hv_n3 :
      ∀ w : (Fin 2 × Fin d2 × Fin d3) → ℂ,
        Module.finrank ℂ (LinearMap.ker
          (LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
            Finset.univ.sum fun k : Fin d3 =>
              v (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ))) ≤
        Module.finrank ℂ (LinearMap.ker
          (LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
            Finset.univ.sum fun k : Fin d3 =>
              w (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ))) := by
    intro w
    by_cases hcase : 2 * d2 ≤ d3
    · have hs_eq : s = d2 := by dsimp [s]; simp [hcase]
      have hker_le :
          Module.finrank ℂ (LinearMap.ker
            (LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
              Finset.univ.sum fun k : Fin d3 =>
                v (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ))) ≤ d3 - 2 * d2 := by
        let projTail : (Fin d3 → ℂ) →ₗ[ℂ] ({k : Fin d3 // 2 * d2 ≤ k.val} → ℂ) :=
          LinearMap.pi fun k => LinearMap.proj k.val
        let K := LinearMap.ker
          (LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
            Finset.univ.sum fun k : Fin d3 =>
              v (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ))
        have hinj : Function.Injective (projTail.comp K.subtype) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          rintro ⟨x, hx⟩ hpx
          rw [LinearMap.mem_ker] at hpx hx
          ext k
          by_cases hk1 : k.val < d2
          · have h0 := congrFun hx (0, ⟨k.val, hk1⟩)
            simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
              LinearMap.proj_apply, Pi.zero_apply, v, ↓reduceIte] at h0
            rw [Finset.sum_eq_single k] at h0
            · simpa using h0
            · intro k' _ hne
              have : k'.val ≠ k.val := fun h => hne (Fin.ext h)
              rw [if_neg this]; simp
            · intro h; exact absurd (Finset.mem_univ k) h
          · by_cases hk2 : k.val < 2 * d2
            · have h1 := congrFun hx (1, ⟨k.val - d2, by omega⟩)
              simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
                LinearMap.proj_apply, Pi.zero_apply, v, h10, ↓reduceIte, hs_eq] at h1
              rw [Finset.sum_eq_single k] at h1
              · have hkeq : k.val = d2 + (k.val - d2) := by omega
                rw [if_pos hkeq, one_smul] at h1
                exact h1
              · intro k' _ hne
                have hkneq : k'.val ≠ d2 + (k.val - d2) := by
                  intro h; apply hne; apply Fin.ext; omega
                rw [if_neg hkneq, zero_smul]
              · intro h; exact absurd (Finset.mem_univ k) h
            · have ht := congrFun hpx ⟨k, by omega⟩
              simpa [projTail] using ht
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        have hcard :
            Fintype.card {k : Fin d3 // 2 * d2 ≤ k.val} = d3 - 2 * d2 := by
          rw [Fintype.card_subtype]
          have hset :
              (Finset.univ.filter (fun k : Fin d3 => 2 * d2 ≤ k.val)).card =
                (Finset.Ico (2 * d2) d3).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              simp only [Finset.mem_Ico]
              exact ⟨hk, k.isLt⟩
            · intro a _ b _ hab; exact Fin.ext hab
            · intro m hm
              simp only [Finset.mem_Ico] at hm
              exact ⟨⟨m, hm.2⟩, by simp [hm.1], rfl⟩
          rw [hset, Nat.card_Ico]
        simpa [Module.finrank_pi, hcard] using hle
      have hlower :
          d3 - 2 * d2 ≤ Module.finrank ℂ (LinearMap.ker
            (LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
              Finset.univ.sum fun k : Fin d3 =>
                w (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ))) := by
        let fw : (Fin d3 → ℂ) →ₗ[ℂ] ((Fin 2 × Fin d2) → ℂ) :=
          LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
            Finset.univ.sum fun k : Fin d3 =>
              w (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ)
        change d3 - 2 * d2 ≤ Module.finrank ℂ (LinearMap.ker fw)
        have hrn := LinearMap.finrank_range_add_finrank_ker fw
        have hdom : Module.finrank ℂ (Fin d3 → ℂ) = d3 := by simp
        have hcod : Module.finrank ℂ ((Fin 2 × Fin d2) → ℂ) = 2 * d2 := by simp
        have hrle : Module.finrank ℂ (LinearMap.range fw) ≤ 2 * d2 := by
          rw [← hcod]; exact Submodule.finrank_le _
        rw [hdom] at hrn
        omega
      exact hker_le.trans hlower
    · have hs_eq : s = d3 - d2 := by dsimp [s]; simp [hcase]
      have h0 :
          Module.finrank ℂ (LinearMap.ker
            (LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
              Finset.univ.sum fun k : Fin d3 =>
                v (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ))) = 0 := by
        rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
        intro x hx
        rw [LinearMap.mem_ker] at hx
        funext k
        have hkl := k.isLt
        by_cases hk : k.val < d2
        · have h0 := congrFun hx (0, ⟨k.val, hk⟩)
          simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.proj_apply, Pi.zero_apply, v, ↓reduceIte] at h0
          rw [Finset.sum_eq_single k] at h0
          · simpa using h0
          · intro k' _ hne
            have : k'.val ≠ k.val := fun h => hne (Fin.ext h)
            rw [if_neg this, zero_smul]
          · intro h; exact absurd (Finset.mem_univ k) h
        · have h1 := congrFun hx (1, ⟨k.val - s, by omega⟩)
          simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.proj_apply, Pi.zero_apply, v, h10, ↓reduceIte] at h1
          rw [Finset.sum_eq_single k] at h1
          · have hkeq : k.val = s + (k.val - s) := by omega
            rw [if_pos hkeq, one_smul] at h1
            exact h1
          · intro k' _ hne
            have hkneq : k'.val ≠ s + (k.val - s) := by
              intro h; apply hne; apply Fin.ext; omega
            rw [if_neg hkneq, zero_smul]
          · intro h; exact absurd (Finset.mem_univ k) h
      rw [h0]
      exact Nat.zero_le _
  have hv_n123 :
      Module.finrank ℂ (LinearMap.ker
        ((LinearMap.pi fun (ab : Fin 2 × Fin 2) =>
            Finset.univ.sum fun j : Fin d2 =>
              Finset.univ.sum fun k : Fin d3 =>
                v (ab.1, j, k) • (LinearMap.proj (ab.2, j, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
          ((LinearMap.pi fun (ab : Fin d2 × Fin d2) =>
              Finset.univ.sum fun i : Fin 2 =>
                Finset.univ.sum fun k : Fin d3 =>
                  v (i, ab.1, k) • (LinearMap.proj (i, ab.2, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
            (LinearMap.pi fun (ab : Fin d3 × Fin d3) =>
              Finset.univ.sum fun i : Fin 2 =>
                Finset.univ.sum fun j : Fin d2 =>
                  v (i, j, ab.1) • (LinearMap.proj (i, j, ab.2) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ))))) = 0 := by
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hw2 : (LinearMap.pi fun (ab : Fin d2 × Fin d2) =>
        Finset.univ.sum fun i : Fin 2 =>
          Finset.univ.sum fun k : Fin d3 =>
            v (i, ab.1, k) • (LinearMap.proj (i, ab.2, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)) w = 0 :=
      (Prod.mk.inj (Prod.mk.inj hw).2).1
    have hw3 : (LinearMap.pi fun (ab : Fin d3 × Fin d3) =>
        Finset.univ.sum fun i : Fin 2 =>
          Finset.univ.sum fun j : Fin d2 =>
            v (i, j, ab.1) • (LinearMap.proj (i, j, ab.2) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)) w = 0 :=
      (Prod.mk.inj (Prod.mk.inj hw).2).2
    have hb2 : ∀ a b : Fin d2,
        w (0, b, ⟨a.val, lt_trans a.isLt hd23⟩) +
          w (1, b, ⟨s + a.val, by have := a.isLt; omega⟩) = 0 := by
      intro a b
      have h := congrFun hw2 (a, b)
      simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.zero_apply, Fin.sum_univ_two, LinearMap.add_apply, v, ↓reduceIte, h10] at h
      have hsum0 :
          (∑ k : Fin d3, (if k.val = a.val then (1 : ℂ) else 0) • w (0, b, k)) =
            w (0, b, ⟨a.val, lt_trans a.isLt hd23⟩) := by
        rw [Finset.sum_eq_single ⟨a.val, lt_trans a.isLt hd23⟩]
        · simp
        · intro k _ hne
          have : k.val ≠ a.val := fun hk => hne (Fin.ext hk)
          rw [if_neg this, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsum1 :
          (∑ k : Fin d3, (if k.val = s + a.val then (1 : ℂ) else 0) • w (1, b, k)) =
            w (1, b, ⟨s + a.val, by have := a.isLt; omega⟩) := by
        rw [Finset.sum_eq_single ⟨s + a.val, by have := a.isLt; omega⟩]
        · simp
        · intro k _ hne
          have : k.val ≠ s + a.val := fun hk => hne (Fin.ext hk)
          rw [if_neg this, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum0, hsum1] at h
      exact h
    have hb3 : ∀ a b : Fin d3,
        (∑ j : Fin d2, (if a.val = j.val then (1 : ℂ) else 0) • w (0, j, b)) +
          (∑ j : Fin d2, (if a.val = s + j.val then (1 : ℂ) else 0) • w (1, j, b)) = 0 := by
      intro a b
      have h := congrFun hw3 (a, b)
      simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.zero_apply, Fin.sum_univ_two, LinearMap.add_apply, v, ↓reduceIte, h10] at h
      exact h
    have hb3_0 : ∀ (j : Fin d2) (b : Fin d3), j.val < s → w (0, j, b) = 0 := by
      intro j b hj
      have h := hb3 ⟨j.val, lt_trans j.isLt hd23⟩ b
      have h0 :
          (∑ j' : Fin d2, (if j.val = j'.val then (1 : ℂ) else 0) • w (0, j', b)) = w (0, j, b) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; have : j.val ≠ j'.val := fun h => hne (Fin.ext h.symm); rw [if_neg this, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have h1 :
          (∑ j' : Fin d2, (if j.val = s + j'.val then (1 : ℂ) else 0) • w (1, j', b)) = 0 := by
        apply Finset.sum_eq_zero
        intro j' _; have : j.val ≠ s + j'.val := by omega
        rw [if_neg this, zero_smul]
      rw [h0, h1, add_zero] at h
      exact h
    have hb3_1 : ∀ (j : Fin d2) (b : Fin d3), d2 ≤ s + j.val → w (1, j, b) = 0 := by
      intro j b hj
      have h := hb3 ⟨s + j.val, by have := j.isLt; omega⟩ b
      have h0 :
          (∑ j' : Fin d2, (if s + j.val = j'.val then (1 : ℂ) else 0) • w (0, j', b)) = 0 := by
        apply Finset.sum_eq_zero
        intro j' _; have := j'.isLt; have : s + j.val ≠ j'.val := by omega
        rw [if_neg this, zero_smul]
      have h1 :
          (∑ j' : Fin d2, (if s + j.val = s + j'.val then (1 : ℂ) else 0) • w (1, j', b)) =
            w (1, j, b) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne
          have : s + j.val ≠ s + j'.val := fun h => hne (Fin.ext (by (try dsimp only); omega))
          rw [if_neg this, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [h0, h1, zero_add] at h
      exact h
    have hb3_mid : ∀ (j : Fin d2) (b : Fin d3) (hjs : s ≤ j.val),
        w (0, j, b) + w (1, ⟨j.val - s, by have := j.isLt; omega⟩, b) = 0 := by
      intro j b hjs
      have hjl := j.isLt
      have h := hb3 ⟨j.val, lt_trans j.isLt hd23⟩ b
      have h0 :
          (∑ j' : Fin d2, (if j.val = j'.val then (1 : ℂ) else 0) • w (0, j', b)) = w (0, j, b) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; have : j.val ≠ j'.val := fun h => hne (Fin.ext h.symm); rw [if_neg this, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have h1 :
          (∑ j' : Fin d2, (if j.val = s + j'.val then (1 : ℂ) else 0) • w (1, j', b)) =
            w (1, ⟨j.val - s, by omega⟩, b) := by
        rw [Finset.sum_eq_single ⟨j.val - s, by omega⟩]
        · have hjeq : j.val = s + (j.val - s) := by omega
          rw [if_pos hjeq, one_smul]
        · intro j' _ hne
          have hjneq : j.val ≠ s + j'.val := by
            intro heq; apply hne; apply Fin.ext; dsimp; omega
          rw [if_neg hjneq, zero_smul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h0, h1] at h
      exact h
    by_cases hcase : 2 * d2 ≤ d3
    · have hs_eq : s = d2 := by dsimp [s]; simp [hcase]
      funext ⟨i, j, k⟩
      have hjl := j.isLt
      fin_cases i
      · exact hb3_0 j k (by omega)
      · exact hb3_1 j k (by omega)
    · have hs_eq : s = d3 - d2 := by dsimp [s]; simp [hcase]
      have hw0_lt : ∀ (m : ℕ) (j : Fin d2) (k : Fin d3), j.val = m → j.val < k.val → w (0, j, k) = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro j k hjm hjk
          have hjl := j.isLt
          have hkl := k.isLt
          by_cases hjs : j.val < s
          · exact hb3_0 j k hjs
          · have hjs' : s ≤ j.val := Nat.le_of_not_lt hjs
            have hks : s ≤ k.val := by omega
            have hks_lt : k.val - s < d2 := by omega
            have h1 := hb3_mid j k hjs'
            have h2 := hb2 ⟨k.val - s, hks_lt⟩ ⟨j.val - s, by omega⟩
            have hk_eq : (⟨s + (k.val - s), by omega⟩ : Fin d3) = k := Fin.ext (by (try dsimp only); omega)
            rw [hk_eq] at h2
            have hprev : w (0, ⟨j.val - s, by omega⟩,
                ⟨k.val - s, lt_trans hks_lt hd23⟩) = 0 :=
              ih (j.val - s) (by omega) ⟨j.val - s, by omega⟩
                ⟨k.val - s, lt_trans hks_lt hd23⟩ rfl (by dsimp; omega)
            rw [hprev, zero_add] at h2
            rw [h2, add_zero] at h1
            exact h1
      have hw0_ge : ∀ (m : ℕ) (j : Fin d2) (k : Fin d3), d2 - 1 - j.val = m → k.val ≤ j.val → w (0, j, k) = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro j k hjm hkj
          have hjl := j.isLt
          have hkl := k.isLt
          have hkd2 : k.val < d2 := lt_of_le_of_lt hkj j.isLt
          have h2 := hb2 ⟨k.val, hkd2⟩ j
          have hk_eq : (⟨k.val, lt_trans hkd2 hd23⟩ : Fin d3) = k := Fin.ext rfl
          rw [hk_eq] at h2
          by_cases htop : d2 ≤ s + j.val
          · have h1 := hb3_1 j ⟨s + k.val, by omega⟩ htop
            rw [h1, add_zero] at h2
            exact h2
          · have htop' : s + j.val < d2 := Nat.lt_of_not_ge htop
            have h1 := hb3_mid ⟨s + j.val, htop'⟩ ⟨s + k.val, by omega⟩ (by dsimp; omega)
            have hj_eq : (⟨s + j.val - s, by omega⟩ : Fin d2) = j := Fin.ext (by (try dsimp only); omega)
            rw [hj_eq] at h1
            have hnext : w (0, ⟨s + j.val, htop'⟩, ⟨s + k.val, by omega⟩) = 0 :=
              ih (d2 - 1 - (s + j.val)) (by omega) ⟨s + j.val, htop'⟩ ⟨s + k.val, by omega⟩
                rfl (by dsimp; omega)
            rw [hnext, zero_add] at h1
            rw [h1, add_zero] at h2
            exact h2
      have hw0 : ∀ (j : Fin d2) (k : Fin d3), w (0, j, k) = 0 := by
        intro j k
        by_cases hjk : j.val < k.val
        · exact hw0_lt j.val j k rfl hjk
        · exact hw0_ge (d2 - 1 - j.val) j k rfl (Nat.le_of_not_lt hjk)
      funext ⟨i, j, k⟩
      have hjl := j.isLt
      fin_cases i
      · exact hw0 j k
      · by_cases htop : d2 ≤ s + j.val
        · exact hb3_1 j k htop
        · have htop' : s + j.val < d2 := Nat.lt_of_not_ge htop
          have h1 := hb3_mid ⟨s + j.val, htop'⟩ k (by dsimp; omega)
          have hj_eq : (⟨s + j.val - s, by omega⟩ : Fin d2) = j := Fin.ext (by (try dsimp only); omega)
          rw [hj_eq, hw0 ⟨s + j.val, htop'⟩ k, zero_add] at h1
          exact h1
  have hv_inMEC :
      ∀ w : (Fin 2 × Fin d2 × Fin d3) → ℂ,
        Module.finrank ℂ (LinearMap.ker
          (LinearMap.pi fun (jk : Fin d2 × Fin d3) =>
            Finset.univ.sum fun i : Fin 2 =>
              v (i, jk.1, jk.2) • (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))) ≤
          Module.finrank ℂ (LinearMap.ker
            (LinearMap.pi fun (jk : Fin d2 × Fin d3) =>
              Finset.univ.sum fun i : Fin 2 =>
                w (i, jk.1, jk.2) • (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))) ∧
        Module.finrank ℂ (LinearMap.ker
          (LinearMap.pi fun (ik : Fin 2 × Fin d3) =>
            Finset.univ.sum fun j : Fin d2 =>
              v (ik.1, j, ik.2) • (LinearMap.proj j : (Fin d2 → ℂ) →ₗ[ℂ] ℂ))) ≤
          Module.finrank ℂ (LinearMap.ker
            (LinearMap.pi fun (ik : Fin 2 × Fin d3) =>
              Finset.univ.sum fun j : Fin d2 =>
                w (ik.1, j, ik.2) • (LinearMap.proj j : (Fin d2 → ℂ) →ₗ[ℂ] ℂ))) ∧
        Module.finrank ℂ (LinearMap.ker
          (LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
            Finset.univ.sum fun k : Fin d3 =>
              v (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ))) ≤
          Module.finrank ℂ (LinearMap.ker
            (LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
              Finset.univ.sum fun k : Fin d3 =>
                w (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ))) ∧
        Module.finrank ℂ (LinearMap.ker
          ((LinearMap.pi fun (ab : Fin 2 × Fin 2) =>
              Finset.univ.sum fun j : Fin d2 =>
                Finset.univ.sum fun k : Fin d3 =>
                  v (ab.1, j, k) • (LinearMap.proj (ab.2, j, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
            ((LinearMap.pi fun (ab : Fin d2 × Fin d2) =>
                Finset.univ.sum fun i : Fin 2 =>
                  Finset.univ.sum fun k : Fin d3 =>
                    v (i, ab.1, k) • (LinearMap.proj (i, ab.2, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
              (LinearMap.pi fun (ab : Fin d3 × Fin d3) =>
                Finset.univ.sum fun i : Fin 2 =>
                  Finset.univ.sum fun j : Fin d2 =>
                    v (i, j, ab.1) • (LinearMap.proj (i, j, ab.2) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ))))) ≤
          Module.finrank ℂ (LinearMap.ker
            ((LinearMap.pi fun (ab : Fin 2 × Fin 2) =>
                Finset.univ.sum fun j : Fin d2 =>
                  Finset.univ.sum fun k : Fin d3 =>
                    w (ab.1, j, k) • (LinearMap.proj (ab.2, j, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
              ((LinearMap.pi fun (ab : Fin d2 × Fin d2) =>
                  Finset.univ.sum fun i : Fin 2 =>
                    Finset.univ.sum fun k : Fin d3 =>
                      w (i, ab.1, k) • (LinearMap.proj (i, ab.2, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
                (LinearMap.pi fun (ab : Fin d3 × Fin d3) =>
                  Finset.univ.sum fun i : Fin 2 =>
                    Finset.univ.sum fun j : Fin d2 =>
                      w (i, j, ab.1) • (LinearMap.proj (i, j, ab.2) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ))))) := by
    intro w
    refine ⟨?_, ?_, hv_n3 w, ?_⟩
    · rw [hv_n1]; exact Nat.zero_le _
    · rw [hv_n2]; exact Nat.zero_le _
    · rw [hv_n123]; exact Nat.zero_le _
  refine ⟨⟨v, hv_inMEC, hv_card⟩, ?_⟩
  intro w hw_inMEC
  by_contra hlt
  push_neg at hlt
  have hcard_lt :
      (Finset.univ.filter (fun p : Fin 2 × Fin d2 × Fin d3 => w p ≠ 0)).card <
        Fintype.card (Fin 2 × Fin d2) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hlt
  obtain ⟨⟨i0, j0⟩, hmiss⟩ :=
    card_image_lt_of_card_lt
      (Finset.univ.filter (fun p : Fin 2 × Fin d2 × Fin d3 => w p ≠ 0))
      (fun p => (p.1, p.2.1)) hcard_lt
  have hw_zero : ∀ k : Fin d3, w (i0, j0, k) = 0 := by
    intro k
    by_contra hne
    exact hmiss (i0, j0, k) (by simp [hne]) rfl
  let i1 : Fin 2 := 1 - i0
  let φ : (Fin d3 → ℂ) →ₗ[ℂ] (Fin d2 → ℂ) :=
    LinearMap.pi fun a : Fin d2 =>
      if a = j0 then
        Finset.univ.sum fun k : Fin d3 =>
          w (i1, j0, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ)
      else
        Finset.univ.sum fun k : Fin d3 =>
          w (i0, a, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ)
  have hdim_lt : Module.finrank ℂ (Fin d2 → ℂ) < Module.finrank ℂ (Fin d3 → ℂ) := by
    simpa using hd23
  obtain ⟨u, hu_ne, hu_ker⟩ := exists_ne_zero_ker_of_lt φ hdim_lt
  let z : (Fin 2 × Fin d2 × Fin d3) → ℂ := fun p =>
    if p.1 = i0 ∧ p.2.1 = j0 then u p.2.2 else 0
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hu_ne
    funext k
    have := congrFun hz0 (i0, j0, k)
    simpa [z] using this
  have hz_mem :
      z ∈ LinearMap.ker
        ((LinearMap.pi fun (ab : Fin 2 × Fin 2) =>
            Finset.univ.sum fun j : Fin d2 =>
              Finset.univ.sum fun k : Fin d3 =>
                w (ab.1, j, k) • (LinearMap.proj (ab.2, j, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
          ((LinearMap.pi fun (ab : Fin d2 × Fin d2) =>
              Finset.univ.sum fun i : Fin 2 =>
                Finset.univ.sum fun k : Fin d3 =>
                  w (i, ab.1, k) • (LinearMap.proj (i, ab.2, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
            (LinearMap.pi fun (ab : Fin d3 × Fin d3) =>
              Finset.univ.sum fun i : Fin 2 =>
                Finset.univ.sum fun j : Fin d2 =>
                  w (i, j, ab.1) • (LinearMap.proj (i, j, ab.2) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)))) := by
    simp only [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero]
    refine ⟨?_, ?_, ?_⟩
    · funext ⟨a, b⟩
      simp only [LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, Pi.zero_apply, z]
      by_cases hb : b = i0
      · subst hb
        rw [Finset.sum_eq_single j0]
        · by_cases ha : a = b
          · subst ha
            apply Finset.sum_eq_zero
            intro k _; simp [hw_zero k]
          · have hai1 : a = i1 := by
              dsimp [i1]
              fin_cases a <;> fin_cases b <;> simp_all
            subst hai1
            have hφ := congrFun hu_ker j0
            simpa [φ] using hφ
        · intro j _ hj; apply Finset.sum_eq_zero; intro k _; simp [hj]
        · intro hm; exact absurd (Finset.mem_univ j0) hm
      · apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro k _; simp [hb]
    · funext ⟨a, b⟩
      simp only [LinearMap.pi_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.zero_apply, z]
      by_cases hb : b = j0
      · subst hb
        rw [Finset.sum_eq_single i0]
        · by_cases ha : a = b
          · subst ha
            apply Finset.sum_eq_zero
            intro k _; simp [hw_zero k]
          · have hφ := congrFun hu_ker a
            simpa [φ, ha] using hφ
        · intro i _ hi; apply Finset.sum_eq_zero; intro k _; simp [hi]
        · intro hm; exact absurd (Finset.mem_univ i0) hm
      · apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro k _; simp [hb]
    · funext ⟨a, b⟩
      simp only [LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, Pi.zero_apply, z]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i = i0 ∧ j = j0
      · rcases hij with ⟨rfl, rfl⟩
        simp [hw_zero a]
      · simp [hij]
  have hn123_w_le : Module.finrank ℂ (LinearMap.ker
      ((LinearMap.pi fun (ab : Fin 2 × Fin 2) =>
          Finset.univ.sum fun j : Fin d2 =>
            Finset.univ.sum fun k : Fin d3 =>
              w (ab.1, j, k) • (LinearMap.proj (ab.2, j, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
        ((LinearMap.pi fun (ab : Fin d2 × Fin d2) =>
            Finset.univ.sum fun i : Fin 2 =>
              Finset.univ.sum fun k : Fin d3 =>
                w (i, ab.1, k) • (LinearMap.proj (i, ab.2, k) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ)).prod
          (LinearMap.pi fun (ab : Fin d3 × Fin d3) =>
            Finset.univ.sum fun i : Fin 2 =>
              Finset.univ.sum fun j : Fin d2 =>
                w (i, j, ab.1) • (LinearMap.proj (i, j, ab.2) : ((Fin 2 × Fin d2 × Fin d3) → ℂ) →ₗ[ℂ] ℂ))))) = 0 := by
    have hle := (hw_inMEC v).2.2.2
    rw [hv_n123] at hle
    exact Nat.eq_zero_of_le_zero hle
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at hn123_w_le
  exact hz_ne (hn123_w_le z hz_mem)
