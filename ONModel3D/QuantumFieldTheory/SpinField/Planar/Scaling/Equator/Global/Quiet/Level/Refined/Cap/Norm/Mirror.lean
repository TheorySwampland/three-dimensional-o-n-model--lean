module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cayley.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Chart.Path
import Mathlib.Tactic.FunProp

/-! Inner products of the normalized waves satisfy the exact
midpoint rule. The scalar subtracted from each member of a
family does not vary with the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm

open Critical MeasureTheory Real Filter Set
open NonGaussian (betaChi)
open Planar.Recovery.Plane (project space future reflected_complex mirror_preserving)
open Cap.Scalar (Test Quadrant normalized)
open Level.Even.Sign (antipode)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Cayley (pairing curve middle)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c Δ s : ℝ} (k : Keeps Q antipode)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem same (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (d : Scalar.Law Q c Δ) (a : Quadrant Q c) (hs : s ∈ Ioc (0:ℝ) 1) :
    mean (curve d a s).val = mean (curve d a 1).val := by
  have h := Cayley.middle d a a (fun u _ => (cosh u : ℂ)) hs (by
    change Measurable (fun z : ℝ × ℝ => (cosh z.1 : ℂ))
    fun_prop)
  have hm (f : Test Q c) : (∫ w, (cosh (Level.value c f.f (zeroMirror w)):ℂ) ∂Q.toMeasure) =
      (mean f:ℂ) := by
    rw [mean,← integral_complex_ofReal]
    have ht : Measurable (fun w => (cosh (Level.value c f.f w):ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (value_measurable c f.f).cosh
    have he := integral_map (μ := Q.toMeasure) hr.measurable.aemeasurable ht.aestronglyMeasurable
    rw [hr.map_eq] at he
    exact he.symm
  apply Complex.ofReal_injective
  rw [← hm,← hm]
  exact h

def response (u v x y : ℝ) : ℂ := ⟪((cosh x-u:ℝ):ℂ),((cosh y-v:ℝ):ℂ)⟫_ℂ

theorem response_measurable (u v : ℝ) : Measurable (Function.uncurry (response u v)) := by
  change Measurable (fun z : ℝ × ℝ => response u v z.1 z.2)
  unfold response
  exact (Continuous.inner (by fun_prop) (by fun_prop)).measurable

theorem entry (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (a b : Test Q c) :
    ⟪Scalar.part k a.wave,Scalar.part k b.wave⟫_ℂ =
      pairing Q c (response (mean a) (mean b)) a.f b.f := by
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hQ).2
  obtain ⟨l,ha,hl⟩ := hQ
  let z := mirror_preserving hν hS hl
  have h (f : Test Q c) := Quarter.center (square k f) (mean f)
  have hh (f : Test Q c) := lift_future (h f)
    (((f.measurable (D := future) f.inside.2).cosh.sub measurable_const).aestronglyMeasurable)
  rw [← projected,← projected,← reflected_complex hν hS ha hl hn (hh a) (hh b),L2.inner_def]
  refine integral_congr_ae ?_
  have he : ⇑(Lp.compMeasurePreservingₗᵢ ℂ zeroMirror z (Level.lift (h a))) =ᵐ[Q.toMeasure]
      fun w => ((cosh (Level.value c a.f (zeroMirror w))-mean a:ℝ):ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ z).trans (z.quasiMeasurePreserving.ae_eq_comp (lift_ae (h a)))
  filter_upwards [he,lift_ae (h b)] with w hw hw'
  rw [hw,hw']
  rfl

theorem mirror (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (d : Scalar.Law Q c Δ) (a b : Quadrant Q c) :
    Gap.Reflects (normalized d k a) (normalized d k b) := by
  intro t ht
  have ht' : t*t ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos ht.1 ht.1,(mul_le_of_le_one_right ht.1.le ht.2).trans ht.2⟩
  obtain ⟨l,_,hl⟩ := id hQ
  have hr := mirror_preserving hν hS hl
  simp only [normalized,entry k hν hS hp hQ,same hr d a ht,same hr d b ht,same hr d b ht']
  exact Cayley.middle d a b _ ht (response_measurable _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Norm
