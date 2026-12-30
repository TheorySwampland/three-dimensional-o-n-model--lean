module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plate.Compact
import Mathlib.Tactic.Linarith

/-! The next insertion gives a traceless symmetric tensor.
It is continuous near every legal additional site, on exactly
the same plane as the original measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Thermal.Exclusion.Delete.Exterior hiding cut
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Entry Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart)
open Window (point centre extent budget probes)
open Packing (sites)

variable {ρ D L e : ℝ} {s : Slots}

open Thermal.Exclusion.Delete.Exterior.Shell (region velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (agreement inner_fixed work shear)
open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open scoped ContDiff

variable {y : Point 2}

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem chart_clear (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s)
    (hy : y ∈ region (Point 2)) (hn : y ∉ sites s) :
    E.Clear (ρ*E.b/4) (Fin.cons (E.b • chart ρ t y) (centre E.b s ρ t)) := by
  have h := E.centre_clear hρ hr hs
  have hb := E.positive
  have hd := hr.close.distortion y 0
  rw [inner_fixed (x := 0) (by simp), (agreement hy ρ t).self_of_nhds,
    dist_zero_right,dist_zero_right] at hd
  refine ⟨h.1,⟨Fin.cons_injective_iff.mpr ⟨?_,h.2.1.1⟩,?_⟩,?_⟩
  · rintro ⟨i,hi⟩
    have he := hr.injective (hs.2 _ (Window.point_mem s i)) hy
      (smul_right_injective (Point 2) hb.ne' hi)
    exact hn (he ▸ Window.point_mem s i)
  · intro i
    cases i using Fin.cases with
    | zero =>
      show 10*(2*E.b) < ‖E.b • chart ρ t y‖
      rw [norm_smul,Real.norm_of_nonneg hb.le,← mul_assoc,mul_comm _ E.b]
      exact mul_lt_mul_of_pos_left (by linarith only [hy.1,hd.1]) hb
    | succ i => exact h.2.1.2 i
  · intro i
    cases i using Fin.cases with
    | zero =>
      show 64*‖E.b • chart ρ t y‖ < _
      rw [norm_smul,Real.norm_of_nonneg hb.le,mul_left_comm]
      refine lt_trans (b := E.b*8192) (mul_lt_mul_of_pos_left ?_ hb) ?_
      · linarith only [hy.2,hd.2]
      · rw [mul_comm]; exact E.far hρ
    | succ i => exact h.2.2 i

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem score_cons (ρ t : ℝ) (s : Slots) (x : H) (y : Point 2) (a : Entry) :
    E.score ρ ((y,a)::s) t x = (E.b^3)^(s.length+1) *
      E.response (ρ*E.b/4) (labels s) (centre E.b s ρ t) x (E.b • chart ρ t y) a.1 a.2 := by
  have h₁ : labels ((y,a)::s) = Fin.cons (.inr a) (labels s) := by
    funext i
    cases i using Fin.cases <;> rfl
  have h₂ : centre E.b ((y,a)::s) ρ t =
      Fin.cons (E.b • chart ρ t y) (centre E.b s ρ t) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [score,h₁,h₂]
  rfl

open scoped Classical in
def added (ρ t : ℝ) (s : Slots) (x : H) (y : Point 2) : Tensor :=
  if E.Clear (ρ*E.b/4) (Fin.cons (E.b • y) (centre E.b s ρ t)) then
    (E.b^3)^(s.length+1) • E.response (ρ*E.b/4) (labels s) (centre E.b s ρ t) x (E.b • y)
  else 0

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem added_eq (h : E.Clear (ρ*E.b/4) (Fin.cons (E.b • y) (centre E.b s ρ t))) (x : H) :
    E.added ρ t s x y =
      (E.b^3)^(s.length+1) • E.response (ρ*E.b/4) (labels s) (centre E.b s ρ t) x (E.b • y) :=
  ite_eq_left h

theorem slotted (hρ : 2^32 < ρ) (hr : Ready ρ t) (hs : Valid s) (x : H) :
    Flow.Slotted (E.path ρ x) s ρ t
      (E.added ρ t s (Contour.wave E.J E.l E.p (ρ*E.b) x t)) := by
  let z := centre E.b s ρ t
  let w := Contour.wave E.J E.l E.p (ρ*E.b) x t
  refine ⟨?_,?_,?_⟩
  · intro y
    by_cases hy : E.Clear (ρ*E.b/4) (Fin.cons (E.b • y) z)
    · rw [E.added_eq hy,Matrix.trace_smul,E.response_trace _ hy,smul_zero]
      exact ⟨(E.response_symm _ hy w).smul _,rfl⟩
    · simp [added,show ¬ E.Clear (ρ*E.b/4) (Fin.cons (E.b • y) (centre E.b s ρ t)) from hy,
        Matrix.IsSymm]
  · intro y hy hn j
    rw [E.added_eq (E.chart_clear hρ hr hs hy hn)]
    exact E.score_cons _ _ _ _ _ _
  · intro y hy hn
    have h := E.chart_clear hρ hr hs hy hn
    have hc : Continuous (fun q : Point 2 => E.b • q) := by fun_prop
    have he := (E.response_continuous (labels s) w h).comp (x := chart ρ t y)
      (f := fun q => ((z,w),E.b • q)) (continuous_const.prodMk hc).continuousAt
    refine (he.const_smul ((E.b^3)^(s.length+1))).congr_of_eventuallyEq ?_
    exact ((cons_continuous hc continuous_const).continuousAt.eventually
      ((E.clear_open _ _).eventually_mem h)).mono fun _ hq => E.added_eq hq w

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
