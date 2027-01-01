module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Circle

/-! An algebra of real-on-real holomorphic entries on one common disk. Values outside the disk are pinned to the center so that real samples determine the entire entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

def domain (r : ℝ) := ball (0:ℂ) r

def algebra (r : ℝ) : Subalgebra ℝ (ℂ → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f (domain r) ∧
    (∀ x : ℝ, (f x).im = 0) ∧ ∀ z ∉ domain r, f z = f 0}
  add_mem' := by
    rintro f g ⟨hf,hr,hz⟩ ⟨hg,hr',hz'⟩
    exact ⟨fun z h => (hf z h).add (hg z h),fun x => by
      rw [Pi.add_apply,Complex.add_im,hr,hr',add_zero],fun z h =>
      congrArg₂ (· + ·) (hz z h) (hz' z h)⟩
  mul_mem' := by
    rintro f g ⟨hf,hr,hz⟩ ⟨hg,hr',hz'⟩
    exact ⟨fun z h => (hf z h).mul (hg z h),fun x => by
      rw [Pi.mul_apply,Complex.mul_im,hr,hr',mul_zero,zero_mul,add_zero],fun z h =>
      congrArg₂ (· * ·) (hz z h) (hz' z h)⟩
  algebraMap_mem' u := ⟨fun _ _ => analyticAt_const,fun _ => Complex.ofReal_im u,fun _ _ => rfl⟩

abbrev Curve (r : ℝ) := ↥(algebra r)

def point (z : ℂ) : Curve r →ₐ[ℝ] ℂ where
  toFun f := f.val z
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def read (x : ℝ) : Curve r →ₐ[ℝ] ℝ where
  toFun f := (f.val x).re
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    change (f.val x * g.val x).re = (f.val x).re * (g.val x).re
    rw [Complex.mul_re,f.property.2.1,zero_mul,sub_zero]
  commutes' _ := rfl

theorem real_value (f : Curve r) (x : ℝ) : point (x:ℂ) f = (read x f : ℂ) :=
  Complex.ext rfl ((f.property.2.1 x).trans (Complex.ofReal_im _).symm)

theorem regular (f : Curve r) : AnalyticOnNhd ℂ (fun z => point z f) (domain r) :=
  f.property.1

theorem sampled {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℝ}
    (hr : 0 < r) (hu : Tendsto u l (𝓝[≠] 0))
    {f g : Curve r} (h : ∀ᶠ i in l, read (u i) f = read (u i) g) : f = g := by
  have he : Set.EqOn f.val g.val (domain r) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq f.property.1 g.property.1
      (convex_ball (0:ℂ) r).isPreconnected (mem_ball_self hr)
      (Acceleration.Order.real_tendsto.frequently (hu.frequently (Eventually.frequently ?_)))
    filter_upwards [h] with i hi
    exact (real_value f _).trans ((congrArg Complex.ofReal hi).trans (real_value g _).symm)
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ domain r
  · exact he hz
  rw [f.property.2.2 z hz,g.property.2.2 z hz]
  exact he (mem_ball_self hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
