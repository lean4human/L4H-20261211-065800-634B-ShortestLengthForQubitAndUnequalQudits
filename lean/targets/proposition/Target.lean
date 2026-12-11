import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d2 d3 : ℕ), 2 ≤ d2 → d2 < d3 →
    let State := (Fin 2 × Fin d2 × Fin d3) → ℂ
    let flat1 (v : State) : (Fin 2 → ℂ) →ₗ[ℂ] ((Fin d2 × Fin d3) → ℂ) :=
      LinearMap.pi fun (jk : Fin d2 × Fin d3) =>
        Finset.univ.sum fun i : Fin 2 =>
          v (i, jk.1, jk.2) • (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    let flat2 (v : State) : (Fin d2 → ℂ) →ₗ[ℂ] ((Fin 2 × Fin d3) → ℂ) :=
      LinearMap.pi fun (ik : Fin 2 × Fin d3) =>
        Finset.univ.sum fun j : Fin d2 =>
          v (ik.1, j, ik.2) • (LinearMap.proj j : (Fin d2 → ℂ) →ₗ[ℂ] ℂ)
    let flat3 (v : State) : (Fin d3 → ℂ) →ₗ[ℂ] ((Fin 2 × Fin d2) → ℂ) :=
      LinearMap.pi fun (ij : Fin 2 × Fin d2) =>
        Finset.univ.sum fun k : Fin d3 =>
          v (ij.1, ij.2, k) • (LinearMap.proj k : (Fin d3 → ℂ) →ₗ[ℂ] ℂ)
    let block1 (v : State) : State →ₗ[ℂ] ((Fin 2 × Fin 2) → ℂ) :=
      LinearMap.pi fun (ab : Fin 2 × Fin 2) =>
        Finset.univ.sum fun j : Fin d2 =>
          Finset.univ.sum fun k : Fin d3 =>
            v (ab.1, j, k) • (LinearMap.proj (ab.2, j, k) : State →ₗ[ℂ] ℂ)
    let block2 (v : State) : State →ₗ[ℂ] ((Fin d2 × Fin d2) → ℂ) :=
      LinearMap.pi fun (ab : Fin d2 × Fin d2) =>
        Finset.univ.sum fun i : Fin 2 =>
          Finset.univ.sum fun k : Fin d3 =>
            v (i, ab.1, k) • (LinearMap.proj (i, ab.2, k) : State →ₗ[ℂ] ℂ)
    let block3 (v : State) : State →ₗ[ℂ] ((Fin d3 × Fin d3) → ℂ) :=
      LinearMap.pi fun (ab : Fin d3 × Fin d3) =>
        Finset.univ.sum fun i : Fin 2 =>
          Finset.univ.sum fun j : Fin d2 =>
            v (i, j, ab.1) • (LinearMap.proj (i, j, ab.2) : State →ₗ[ℂ] ℂ)
    let joint (v : State) : State →ₗ[ℂ]
        (((Fin 2 × Fin 2) → ℂ) ×
          (((Fin d2 × Fin d2) → ℂ) × ((Fin d3 × Fin d3) → ℂ))) :=
      (block1 v).prod ((block2 v).prod (block3 v))
    let n1 (v : State) := Module.finrank ℂ (LinearMap.ker (flat1 v))
    let n2 (v : State) := Module.finrank ℂ (LinearMap.ker (flat2 v))
    let n3 (v : State) := Module.finrank ℂ (LinearMap.ker (flat3 v))
    let n123 (v : State) := Module.finrank ℂ (LinearMap.ker (joint v))
    let inMEC (v : State) : Prop :=
      ∀ w : State, n1 v ≤ n1 w ∧ n2 v ≤ n2 w ∧ n3 v ≤ n3 w ∧ n123 v ≤ n123 w
    let length (v : State) : ℕ := by
      classical
      exact (Finset.univ.filter (fun p : Fin 2 × Fin d2 × Fin d3 => v p ≠ 0)).card
    (∃ v : State, inMEC v ∧ length v = 2 * d2) ∧
      (∀ w : State, inMEC w → 2 * d2 ≤ length w)
