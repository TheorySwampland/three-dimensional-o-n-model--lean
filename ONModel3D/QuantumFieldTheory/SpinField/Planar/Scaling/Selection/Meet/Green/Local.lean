module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Kernel

/-! A local three-row identity suffices for the reconstruction of
every finite-support vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K ρ : ℝ} {A : ℤ → H × H × H →L[ℝ] G} {P : H →L[ℝ] X}

def isolated (j : ℤ) (u : H) (i : ℤ) := if i = j then u else 0

omit [NormedSpace ℝ H] in
theorem isolated_zero {j k : ℤ} (u : H) (hk : k ∉ Icc (j-1) (j+1)) :
    neighbors (isolated j u) k = 0 := by
  rw [mem_Icc] at hk
  simp only [neighbors, isolated, ite_eq_right (show k-1 ≠ j by omega),
    ite_eq_right (show k ≠ j by omega), ite_eq_right (show k+1 ≠ j by omega)]
  rfl

omit [NormedSpace ℝ H] in
theorem split {n : ℕ} {z : ℤ → H} (h : ∀ i : ℤ, n < i.natAbs → z i = 0) :
    z = ∑ j ∈ Icc (-(n:ℤ)) n, isolated j (z j) := by
  ext i
  rw [Finset.sum_apply]
  simp only [isolated, sum_ite_eq]
  split
  · rfl
  · next hi => rw [mem_Icc] at hi; exact h _ (by omega)

/-- Verification on one impulse uses just the three incident rows
and the central pin when j is zero. -/
structure Local (A : ℤ → H × H × H →L[ℝ] G) (P : H →L[ℝ] X) (ρ K : ℝ) where
  center : ℤ → X →L[ℝ] H
  row : ℤ → ℤ → G →L[ℝ] H
  anchor : ∀ i, ‖center i‖ ≤ K
  entry : ∀ i j, ‖row i j‖ ≤ K *
    (exp (-ρ * (j-i).natAbs) + (if j.natAbs ≤ i.natAbs then 1 else 0))
  impulse : ∀ i j u, isolated j u i = center i (P (isolated j u 0)) +
    ∑ k ∈ Icc (j-1) (j+1), row i k (A k (neighbors (isolated j u) k))

namespace Local

variable (L : Local A P ρ K)

def applyOn (S : Finset ℤ) (i : ℤ) : (ℤ → H) →ₗ[ℝ] H where
  toFun z := L.center i (P (z 0)) + ∑ k ∈ S, L.row i k (A k (neighbors z k))
  map_add' z w := by
    have ha k : neighbors (z+w) k = neighbors z k + neighbors w k := rfl
    simp only [Pi.add_apply, map_add, ha, sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' c z := by
    have hs k : neighbors (c • z) k = c • neighbors z k := rfl
    simp only [Pi.smul_apply, map_smul, hs, RingHom.id_apply, smul_add, Finset.smul_sum]

def kernel : Kernel A P ρ K where
  center := L.center
  row := L.row
  anchor := L.anchor
  entry := L.entry
  recover n z hz i := by
    let S := Icc (-(n:ℤ)-1) (n+1)
    change z i = L.applyOn S i z
    rw [split hz, Finset.sum_apply, map_sum]
    refine sum_congr rfl fun j hj => ?_
    have hs : Icc (j-1) (j+1) ⊆ S := by
      intro k hk
      rw [mem_Icc] at hj hk
      exact mem_Icc.mpr (by omega)
    rw [L.impulse]
    change _ = L.center i (P (isolated j (z j) 0)) +
      ∑ k ∈ S, L.row i k (A k (neighbors (isolated j (z j)) k))
    apply congrArg (L.center i (P (isolated j (z j) 0)) + ·)
    apply sum_subset hs
    intro k _ hk
    rw [isolated_zero _ hk, map_zero, map_zero]

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
