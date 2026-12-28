module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Linear

/-! Conversion between physical positions and net coordinates. A
translation label pays one spacing factor, while the rotation about
an individual sensor is independent of that spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Matrix Chain


def dilate (c : ℝ) (p : Probe) : Probe := (c • p.1, p.2)

theorem dilate_probe (c : ℝ) (b : Label) : dilate c (Chain.probe b) = cost c b • Chain.probe b := by
  by_cases h : b.1 = 0 <;> simp [dilate, Chain.probe, cost, h]

theorem dilate_center (c : ℝ) (x y : Point 2) :
    center (c • x) (c • y) = c • center x y := by
  rw [center, center, ← smul_add, smul_comm]

theorem dilate_moment (c : ℝ) (m x : Point 2) (p : Probe) :
    moment (c • m) (c • x) p = moment m x (dilate c p) := by
  simp only [moment, dilate, ← smul_sub, map_smul, LinearMap.smul_apply]

theorem dilate_pair (A : Tensor) (c : ℝ) (x y : Point 2) (p q : Probe) :
    Chain.pair A (c • x) (c • y) p q = Chain.pair A x y (dilate c p) (dilate c q) := by
  simp only [Chain.pair, dilate_center, dilate_moment, ← smul_sub, mulVec_smul,
    map_smul, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
  simp [dilate, smul_dotProduct]

theorem dilate_vertex (c : ℝ) (r w p q : Point 2) :
    vertex r (c • c • w) p q = vertex r w (c • p) (c • q) := by
  simp only [vertex, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem dilate_edge (A : Tensor) (c : ℝ) (x : Fin 3 → Point 2) (p : Fin 3 → Probe)
    (u v t : Point 2) : edge A (fun i => c • x i) p (c • u) (c • v) (c • t) =
      edge A x (dilate c ∘ p) u v t := by
  dsimp only [edge, Function.comp_apply]
  rw [dilate_center, ← smul_sub, ← smul_sub, ← smul_add, smul_comm (1 / 6 : ℝ) c,
    mulVec_smul, ← smul_sub, map_smul, map_smul, LinearMap.smul_apply]
  simp only [dilate_moment, dilate_vertex]
  rfl

theorem dilate_triangle (A : Tensor) (c : ℝ) (x : Fin 3 → Point 2) (p : Fin 3 → Probe) :
    Chain.triangle A (fun i => c • x i) p = Chain.triangle A x (dilate c ∘ p) := by
  simp only [Chain.triangle, dilate_edge]

theorem dilate_weight (n : ℕ) (A : Tensor) (c : ℝ)
    (x : Fin n → Point 2) (b : Fin n → Label) :
    Chain.weight n A (fun i => c • x i) b = c ^ steps b * Chain.weight n A x b := by
  rw [← cost_prod]
  by_cases h₂ : n = 2
  · subst n
    rw [weight_two, weight_two, dilate_pair, dilate_probe, dilate_probe, smul_pair,
      Fin.prod_univ_two]
  by_cases h₃ : n = 3
  · subst n
    rw [weight_three, weight_three, dilate_triangle]
    have he : dilate c ∘ Chain.probe ∘ b =
        fun i => cost c (b i) • Chain.probe (b i) := funext fun i => dilate_probe c (b i)
    rw [he]
    exact smul_triangle A x (Chain.probe ∘ b) (fun i => cost c (b i))
  rw [weight_zero h₂ h₃, weight_zero h₂ h₃, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
