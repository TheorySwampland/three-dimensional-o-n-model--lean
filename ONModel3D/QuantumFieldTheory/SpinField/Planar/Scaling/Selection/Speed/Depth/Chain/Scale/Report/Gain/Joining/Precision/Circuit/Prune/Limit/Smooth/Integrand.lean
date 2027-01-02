module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Limit.Smooth.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Moment

/-! The product with the external block has a measurable representative
given by the zero extension off the separated locus. For almost every
external configuration it is continuous in the moving points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open MeasureTheory Filter
open QFTInfra.Foundation (Config Point)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (mass)
open Critical.Interaction (Kernel)
open Chain.Scale.Report.Gain.Joining.Spherical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical Topology

variable {n m : ℕ} {b : Block} {x : Config 2 n} {d : ℝ} {K : Kernel 2}

theorem append_continuous : Continuous (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact (continuous_apply i).comp continuous_fst
  | right j => simp only [Fin.append_right]; exact (continuous_apply j).comp continuous_snd

def integrand (K : Kernel 2) (b : Block) (c : Fin n → Fin 2) (x : Config 2 n)
    (y : Config 2 b.n) := K (n+b.n) (Fin.append c b.l) (Fin.append x y) * mass b.f y

variable (hc : ∀ k a, ContinuousOn (K k a) {v | Function.Injective v})
    (h : Margin b x d)

include hc h

theorem measurable (c : Fin n → Fin 2) :
    AEStronglyMeasurable (integrand K b c x) volume := by
  have ha : Continuous (fun y : Config 2 b.n => Fin.append x y) :=
    append_continuous.comp (continuous_const.prodMk continuous_id)
  have hm := (Mixed.Borel.Raw.kernel hc (n+b.n)).comp
    ((measurable_const (a := Fin.append c b.l)).prodMk ha.measurable)
  refine (hm.mul (mass_continuous b).measurable).aestronglyMeasurable.congr ?_
  filter_upwards [ae_injective_config b.n] with y hy
  change (if Function.Injective (Fin.append x y) then
    K (n+b.n) (Fin.append c b.l) (Fin.append x y) else 0) * mass b.f y =
      K (n+b.n) (Fin.append c b.l) (Fin.append x y) * mass b.f y
  by_cases hz : mass b.f y = 0
  · rw [hz,mul_zero,mul_zero]
  rw [ite_eq_left (h.append hy (mass_support (b := b) hz))]

theorem pointwise (c : Fin n → Fin 2) :
    ∀ᵐ y : Config 2 b.n, Tendsto (fun z => integrand K b c z y) (𝓝 x) (𝓝 (integrand K b c x y)) := by
  filter_upwards [ae_injective_config b.n] with y hy
  by_cases hz : mass b.f y = 0
  · simp only [integrand,hz,mul_zero]
    exact tendsto_const_nhds
  have hi := h.append hy (mass_support (b := b) hz)
  have ht := (hc _ (Fin.append c b.l)).continuousAt
    ((Stress.Fixed.Construction.isOpen_injective_config _).mem_nhds hi)
  have ha : Continuous (fun z : Config 2 n => Fin.append z y) :=
    append_continuous.comp (continuous_id.prodMk continuous_const)
  exact (ht.tendsto.comp (ha.tendsto x)).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end
