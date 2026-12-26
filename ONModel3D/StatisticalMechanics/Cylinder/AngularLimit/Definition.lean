module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Uniform
public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Definition
import Mathlib.Tactic

/-! The direction-only opposite-layer kernel in the Hilbert space of the fixed reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

/-- Normalized direction kernel from the large aspect ratio comparison. -/
def V (N L : ℕ+) (ρ : ℝ) (R : ℕ) (z : Layer N L × Layer N L) : ℝ :=
  Laplace.V (Laplace.kappa ρ R L) (normal z.1) (normal z.2)

def allowance (N : ℕ+) (R : ℕ) : ℝ :=
  Real.sqrt (2 * (1 - Real.exp (-Shape.d N * Shape.B R / 2)))

theorem continuous_pair (N : ℕ+) (t : ℝ) :
    Continuous (fun z : Spin N × Spin N => Laplace.V t z.1 z.2) := by
  unfold Laplace.V Laplace.angular
  fun_prop

theorem measurable_V (N L : ℕ+) (ρ : ℝ) (R : ℕ) : Measurable (V N L ρ R) := by
  have hm : Measurable (fun z : Layer N L × Layer N L => (normal z.1).val) :=
    measurable_subtypeVal.comp (Frame.measurable_normal.comp measurable_fst)
  have hn : Measurable (fun z : Layer N L × Layer N L => (normal z.2).val) :=
    measurable_subtypeVal.comp (Frame.measurable_normal.comp measurable_snd)
  unfold V Laplace.V Laplace.angular
  exact (measurable_const.mul ((hm.inner (𝕜 := ℝ) hn).sub_const _)).exp.div_const _

theorem memLp_V (N L : ℕ+) (β ρ : ℝ) (R : ℕ) :
    MemLp (V N L ρ R) 2 (Facing.reference N L β) := by
  let f := fun z : Layer N L × Layer N L => (normal z.1, normal z.2)
  have hf : Measurable f := (Frame.measurable_normal.comp measurable_fst).prodMk
    (Frame.measurable_normal.comp measurable_snd)
  exact ((continuous_pair N (Laplace.kappa ρ R L)).memLp_of_hasCompactSupport
    (μ := (Facing.reference N L β).map f) (HasCompactSupport.of_compactSpace _)).comp_of_map
      hf.aemeasurable

def vector (N L : ℕ+) (β ρ : ℝ) (R : ℕ) : Unitary.W (Facing.law N L β) β :=
  Unitary.vector _ _ (memLp_V N L β ρ R)

theorem integral_snd (hN : 2 ≤ N.val) (L : ℕ+) (β : ℝ) (f : Spin N → ℝ)
    (hf : Continuous f) :
    (∫ z, f (normal z.2) ∂Facing.reference N L β) = ∫ x, f x ∂sphereLaw N := by
  have hp : MeasurePreserving (fun z => normal z.2) (Facing.reference N L β) (sphereLaw N) :=
    (normal_preserving hN L β).comp measurePreserving_snd
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

theorem norm_sq (hN : 2 ≤ N.val) (L : ℕ+) (β ρ : ℝ) (R : ℕ) :
    (∫ z, V N L ρ R z ^ 2 ∂Facing.reference N L β) = 1 := by
  let f := fun x => Laplace.V (Laplace.kappa ρ R L) (north N) x ^ 2
  refine Eq.trans ?_ ((integral_snd hN L β f ((Laplace.continuous_V _ _).pow _)).trans
    (Laplace.integral_sq (Laplace.kappa ρ R L) (north N)))
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Facing.ae_normal N L β)] with z hz
  simp only [V, f, hz]

theorem norm_vector (hN : 2 ≤ N.val) (L : ℕ+) (β ρ : ℝ) (R : ℕ) :
    ‖vector N L β ρ R‖ = 1 := by
  have he : ‖vector N L β ρ R‖ ^ 2 = 1 :=
    (Unitary.norm_vector_sq _ _ (memLp_V N L β ρ R)).trans (norm_sq hN L β ρ R)
  exact (sq_eq_one_iff.mp he).resolve_right (by linarith [norm_nonneg (vector N L β ρ R)])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
