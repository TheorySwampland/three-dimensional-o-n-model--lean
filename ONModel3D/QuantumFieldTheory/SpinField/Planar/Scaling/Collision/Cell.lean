module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Compare

/-! Reading the two-point function on half-open lattice cells. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Δ : ℝ} {K : Point 2 → Point 2 → ℝ}

theorem rounded_dist (a : Spacing) (x : Point 2) : dist (rounded a x) x ≤ a.val := by
  rw [dist_eq_norm]
  exact norm_latticePoint_translationSite_sub_le a.property x

theorem tendsto_rounded (x : Point 2) : Tendsto (fun a => rounded a x) atBot (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun a => rounded_dist a x) tendsto_spacing_zero)

theorem measurable_cell (a : Spacing) : Measurable (cell a) :=
  measurable_translationSite a

theorem measurable_rounded (a : Spacing) : Measurable (rounded a) :=
  (continuous_latticePoint a).measurable.comp (measurable_cell a)

theorem measurable_grid (ν : State) (z : UnitFn) (a : Spacing) :
    Measurable (fun u : Point 2 × Point 2 => grid ν z a u.1 u.2) :=
  measurable_const.mul ((measurable_of_countable (twoPoint ν)).comp
    (((measurable_cell a).comp measurable_fst).sub ((measurable_cell a).comp measurable_snd)))

theorem ae_ne : ∀ᵐ u : Point 2 × Point 2, u.1 ≠ u.2 := by
  rw [Measure.volume_eq_prod]
  exact Bridge.Chain.Local.ae_off_diagonal

theorem tendsto_gridMass (f : RealTest) :
    Tendsto (fun a : Spacing => gridMass a f) atBot (𝓝 (∫ x, f x)) :=
  tendsto_iff_seq_tendsto.mpr fun _ ha =>
    Critical.tendsto_gridMass (tendsto_spacing_zero.comp ha) f

theorem GridLimit.tendsto_grid (hg : GridLimit ν z K) {x y : Point 2} (hne : x ≠ y) :
    Tendsto (fun a => grid ν z a x y) atBot (𝓝 (K x y)) :=
  tendsto_iff_seq_tendsto.mpr fun a ha =>
    hg x y hne a (tendsto_spacing_zero.comp ha) (fun j => cell (a j) x)
      (fun j => cell (a j) y) ((tendsto_rounded x).comp ha) ((tendsto_rounded y).comp ha)

theorem Input.tendsto_pair (h : Input ν S z μ Δ) (f g : RealTest) :
    Tendsto (fun a => pair (law ν S z a) f g) atBot (𝓝 (pair μ f g)) := by
  simpa only [pair, windowPair, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] using (h.limit.2 2 ![componentTest 0 f, componentTest 0 g]).2.2.const_mul 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
