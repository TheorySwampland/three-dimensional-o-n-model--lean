module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Frechet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Plane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of the two test directions on the unit
sphere gives the full plane derivative at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed Motion
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Optics (intensity Whole)
open Critical
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {L V W : Point 2 → ℝ}

def sum (V W : Point 2 → ℝ) (s : ℝ × ℝ) := s.1 • V + s.2 • W

theorem smooth_sum (hv : SmoothTest V) (hw : SmoothTest W) :
    ContDiff ℝ 1 (Function.uncurry (sum V W)) :=
  ((contDiff_fst.comp contDiff_fst).mul ((hv.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp
    contDiff_snd)).add ((contDiff_snd.comp contDiff_fst).mul
      ((hw.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp contDiff_snd))

theorem bounded_sum (hv : SmoothTest V) (hw : SmoothTest W) :
    ∃ R : ℝ, ∀ s : ℝ × ℝ, ‖s‖ = 1 → ∀ z, |sum V W s z| ≤ R := by
  obtain ⟨B,hB⟩ := hv.2
  obtain ⟨M,hM⟩ := hw.2
  refine ⟨B+M,fun s hs z => ?_⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hs
  simp only [sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact (mul_le_of_le_one_left (abs_nonneg _) ((max_le_iff.mp hs.le).1)).trans (hB z)
  exact (mul_le_of_le_one_left (abs_nonneg _) ((max_le_iff.mp hs.le).2)).trans (hM z)

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)
    (hA : ∀ᶠ i in u, IsBoundedObservable (F i).A)

include h hρ hA

theorem plane (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L) (hy : y ≠ 0)
    (hv : SmoothTest V) (hw : SmoothTest W) :
    DifferentiableAt ℝ (fun s => Optics.result A φ d (L+sum V W s) 0 y) 0 := by
  let f i s := sample (F i) (a i) (l i) d (L+sum V W s) y i
  let D : (ℝ × ℝ) →L[ℝ] ℝ :=
    variation A φ d L V y • ContinuousLinearMap.fst ℝ ℝ ℝ +
      variation A φ d L W y • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine (frechet (D := D) (f := f) (g := fun s => Optics.result A φ d (L+sum V W s) 0 y)
    h.setup.large ?_ ?_).differentiableAt
  · intro s
    have hd : SmoothTest (sum V W s) := (hv.mul s.1).add (hw.mul s.2)
    obtain ⟨_,hb⟩ := hd.2
    have he := perturb hp hl.continuous hd.1.continuous hb 1
    rw [one_smul] at he
    exact sample_limit h A hρ he (hl.add (hd.1.of_le (by simp))) hy
  intro s q hs hr t ht hn
  obtain ⟨R,hR⟩ := bounded_sum hv hw
  have he := physical h A hρ hp hl hy (smooth_sum hv hw) hs
    (hr.mono fun _ hi => hR _ hi) ht hn
  have hq : D q = variation A φ d L (sum V W q) y := by
    rw [sum,linear h A hρ hA hp hl hy hv hw]
    change _ * q.1 + _ * q.2 = _
    ring
  rw [hq]
  refine he.congr fun i => ?_
  have ht' : sum V W (t i • s i) = t i • sum V W (s i) := by
    simp only [sum,Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,smul_eq_mul]
  simp only [f,ht',show sum V W 0 = 0 by simp [sum],add_zero]

theorem differentiable (hd : 2 ≤ d) : DifferentiablePair (Optics.result A φ d) := by
  intro z hz b v w hv hw
  have he : Round (fun x => base x + b) := by
    unfold Round
    simpa only [show (fun x => base x + b) - base = (fun _ => b) by
      funext x; simp] using SmoothTest.const b
  exact plane h A hρ hA (Optics.whole hd he) (Optics.smooth he) hz hv hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
