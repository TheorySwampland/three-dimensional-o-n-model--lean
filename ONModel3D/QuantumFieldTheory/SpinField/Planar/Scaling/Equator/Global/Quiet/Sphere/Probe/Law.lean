module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Joint
import Mathlib.Tactic.FinCases

/-! Apply conformal covariance to the same two-slot test before
removing its common puncture. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {μ : FieldLaw 2} {c Δ : ℝ} {a : Point 2}
    {p p' q q' : Point 2 → ℝ} {f g : RealTest}

theorem valued_joint (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ) (f g : RealTest) :
    joint (valued hu f) (valued hu g) =
      (μ.map fun x => c • x).toMeasure.map
        (fun x => (x (componentTest 0 f),x (componentTest 0 g))) := by
  rw [ProbabilityMeasure.toMeasure_map]
  erw [Measure.map_map ((continuous_eval_const (componentTest 0 f)).measurable.prodMk
    (continuous_eval_const (componentTest 0 g)).measurable)
    (scale_law μ c).measurable]
  apply Measure.map_congr
  filter_upwards [valued_ae hu f,valued_ae hu g] with x hx hy
  rw [hx,hy]
  rfl

theorem turned_joint (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hc : Stress.ConformalLaw (μ.map fun x => c • x) Δ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hfa : a ∉ tsupport ⇑f) (hga : a ∉ tsupport ⇑g) :
    joint (valued hu f) (valued hu g) =
      joint (valued hu (turned Δ a f)) (valued hu (turned Δ a g)) := by
  have he := turned_law hc ![f,g] (by
      intro i
      fin_cases i
      · exact hf
      · exact hg) (a := a) (by
      intro i
      fin_cases i
      · exact hfa
      · exact hga)
  have hm (F : Fin 2 → SpinTest 2) : Measurable (fun x : Field 2 => fun i => x (F i)) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have hv : Measurable (fun z : Fin 2 → ℝ => (z 0,z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h := congrArg (Measure.map (fun z : Fin 2 → ℝ => (z 0,z 1))) he
  erw [Measure.map_map hv (hm _),Measure.map_map hv (hm _)] at h
  rw [valued_joint,valued_joint]
  exact h

theorem Reads.transformed {hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ}
    (hc : Stress.ConformalLaw (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hb : Below Δ p) (hd : Below Δ q)
    (hm : Carries Δ a p p') (hn : Carries Δ a q q')
    {X X' Y Y' : Lp ℝ 2 μ.toMeasure} (hx : Reads hu p X) (hy : Reads hu q Y)
    (hx' : Reads hu p' X') (hy' : Reads hu q' Y') :
    joint X Y = joint X' Y' := by
  refine joint_limit (hx.limit (approaches hp hb a) hΔ) (hy.limit (approaches hq hd a) hΔ)
    (hx'.limit (hm.approaches hp hb) hΔ) (hy'.limit (hn.approaches hq hd) hΔ) (fun n => ?_)
  exact turned_joint hu hc (f := punctured hp a n) (g := punctured hq a n)
    (trim_compact p a n) (trim_compact q a n) (trim_off p a n) (trim_off q a n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
