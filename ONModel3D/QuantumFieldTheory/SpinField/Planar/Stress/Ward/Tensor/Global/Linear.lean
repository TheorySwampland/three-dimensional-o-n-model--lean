module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Global.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Linear

/-! # Linearity of the slot and frame variations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction.Global

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open ScalarStressKernel (dimension transform)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {V U : Point 2 → Point 2}

/-- Additivity and homogeneity on smooth velocities are enough for
the induction on infinitesimal conformal motions. -/
structure Linear (F : (Point 2 → Point 2) → ℝ) : Prop where
  add : ∀ {U V}, ContDiff ℝ ∞ U → ContDiff ℝ ∞ V → F (U+V) = F U + F V
  smul : ∀ {U}, ContDiff ℝ ∞ U → ∀ r : ℝ, F (r • U) = r * F U

namespace Linear

variable {F H : (Point 2 → Point 2) → ℝ}

theorem plus (hf : Linear F) (hh : Linear H) : Linear (fun U => F U + H U) where
  add := by
    intro U V hu hv
    rw [hf.add hu hv,hh.add hu hv]; ring
  smul := by
    intro U hu r
    rw [hf.smul hu r,hh.smul hu r,mul_add]

theorem sum {T : Fin n → (Point 2 → Point 2) → ℝ} (ht : ∀ i, Linear (T i)) :
    Linear (fun U => ∑ i, T i U) where
  add := by
    intro U V hu hv
    simp only [fun i => (ht i).add hu hv,Finset.sum_add_distrib]
  smul := by
    intro U hu r
    simp only [fun i => (ht i).smul hu r,Finset.mul_sum]

theorem slot (d : ℝ) (Y : Config 2 n → ℝ) (y : Config 2 n) (i : Fin n) :
    Linear (fun U => localAction d Y y U i) where
  add := by
    intro U V hu hv
    simp only [localAction, Pi.add_apply, Pi.single_add, map_add, Killing.jac_add hu hv,
      Finset.sum_add_distrib]
    ring
  smul := by
    intro U hu r
    simp only [localAction, Pi.smul_apply, Pi.single_smul, map_smul,
      smul_eq_mul, Killing.jac_smul hu r, ← Finset.mul_sum]
    ring

theorem spin (hg : G.IsConformal (fun _ => Δ)) (A : Tensor) (l : Fin n → Fin 2)
    {y : Config 2 (n+1)} (hy : Function.Injective y) :
    Linear (fun U => word G (bracket U (y 0) A) l y) where
  add := by
    intro U V hu hv
    have hh : rotation (U+V) (y 0) = rotation U (y 0) + rotation V (y 0) := by
      ext a b
      simp only [rotation, Matrix.of_apply, Matrix.add_apply, Killing.jac_add hu hv]
      ring
    rw [bracket,hh,add_mul,mul_add,add_sub_add_comm]
    exact (linear hg l hy).map_add _ _
  smul := by
    intro U hu r
    have hh : rotation (r • U) (y 0) = r • rotation U (y 0) := by
      ext a b
      simp only [rotation, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Killing.jac_smul hu r]
      ring
    rw [bracket,hh,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
    exact (linear hg l hy).map_smul _ _

theorem head (hg : G.IsConformal (fun _ => Δ)) (A : Tensor) (l : Fin n → Fin 2)
    {y : Config 2 (n+1)} (hy : Function.Injective y) :
    Linear (atHead G A l y) := by
  unfold atHead
  simpa only [localAction,div_self (by norm_num : (3:ℝ) ≠ 0),one_mul] using
    (slot 3 (word G A l) y 0).plus (spin hg A l hy)

end Linear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction.Global
end
