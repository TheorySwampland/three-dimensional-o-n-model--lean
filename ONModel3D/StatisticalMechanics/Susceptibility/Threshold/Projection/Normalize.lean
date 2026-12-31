module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Pairing
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Mesh

/-! The inner insertion is divided by its own exterior norm. The same
reading is used for the detector, all its translates and the two
directional differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open Filter Synchronous
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond (width)
open scoped Topology

def normalized (ν : State) (X : Reading) (r : ℝ) : Reading := (D ν X r)⁻¹ • X

variable {ν : State} {X : Reading} {a r t : ℝ}

theorem D_smul (ν : State) (X : Reading) (a r : ℝ) :
    D ν (a • X) r = |a| * D ν X r := by
  rw [D,D,map_smul,map_smul,norm_smul,Real.norm_eq_abs]

theorem normalized_D (ν : State) (X : Reading) (r t : ℝ) :
    D ν (normalized ν X r) t = D ν X t / D ν X r := by
  have h : 0 ≤ D ν X r := norm_nonneg _
  rw [normalized,D_smul,abs_of_nonneg (inv_nonneg.mpr h),inv_mul_eq_div]

theorem normalized_unit (h : 0 < D ν X r) : D ν (normalized ν X r) r = 1 := by
  rw [normalized_D,div_self h.ne']

theorem normalized_depends {S : Set Site} (hX : DependsOn X S) :
    DependsOn (normalized ν X r) S := by
  intro σ τ h
  simp only [normalized,ContinuousMap.smul_apply,hX h]

theorem normalized_positive (hX : Positive X) : Positive (normalized ν X r) := by
  obtain ⟨Y,hY,c,rfl⟩ := hX
  let d := (D ν (Y + c • (1 : Reading)) r)⁻¹
  refine ⟨d • Y,.smul (inv_nonneg.mpr (norm_nonneg _)) hY,d*c,?_⟩
  rw [normalized,smul_add,smul_smul]

theorem normalized_centered (hX : E ν X = 0) : E ν (normalized ν X r) = 0 := by
  rw [normalized,map_smul,hX,smul_zero]

theorem normalized_trans (ν : State) (X : Reading) {r t : ℝ} (hr : 0 < D ν X r) :
    normalized ν (normalized ν X r) t = normalized ν X t := by
  rw [normalized, normalized_D, normalized, normalized, smul_smul, inv_div,
    div_mul_eq_mul_div, mul_inv_cancel₀ hr.ne', one_div]

variable {u : ℕ → Reading} {s n : ℕ → ℕ} {R : ℝ}

theorem normalized_inward {j i : ℕ} (hj : j ≤ n i) :
    D ν (normalized ν (u i) (width 1 (mesh s n i))) (width (((2:ℝ)^j)⁻¹) (mesh s n i)) =
      Orbit.inward (dyadic ν s u) n j i := by
  rw [normalized_D,inward_mesh _ _ _ _ hj]

theorem normalized_outer (h : Orbit.Peak (dyadic ν s u) R n) :
    ∀ᶠ i in atTop, ∀ k : ℕ, R^k *
      D ν (normalized ν (u i) (width 1 (mesh s n i))) (width ((2:ℝ)^k) (mesh s n i)) ≤ 1 := by
  filter_upwards [h.pos] with i hi k
  unfold dyadic at hi
  rw [normalized_D, width_scaled, width_mesh, ← mul_assoc, mul_comm ((2:ℝ)^k),
    ← pow_add, ← mul_div_assoc, div_le_one hi]
  exact h.outer i k

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
