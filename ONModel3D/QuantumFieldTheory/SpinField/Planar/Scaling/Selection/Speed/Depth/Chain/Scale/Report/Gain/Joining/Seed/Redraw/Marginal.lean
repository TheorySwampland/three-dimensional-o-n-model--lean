module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Redraw.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Region
import Mathlib.Tactic.Linarith

/-! Marginal consistency is local in the experiment. A single floor
for the limiting law supplies the finite log bounds at every fixed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter Finset MeasureTheory Reference
open Shield Shield.Frontier
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (clip_test)
open Real (exp)
open scoped Classical

open Real (log)
open StatisticalMechanics (move)
open Reflect.Trial (window_box)

variable {A Ω : Type} [Fintype A] [Nonempty A] [MeasurableSpace Ω] {m n R : ℕ} {v i : Site}

omit [Fintype A] [MeasurableSpace Ω] in
theorem read_inside (hw : StatisticalMechanics.move i (box m) ⊆ box R) (Y : Ω → Site → A) (v : Site) (ω : Ω) :
    Reflect.slice i m (read Y v R ω) = read Y (v+i) m ω := by
  rw [read,Reflect.slice_shift hw]
  funext j
  change Y ω (v+(i+j.val)) = Y ω ((v+i)+j.val)
  rw [add_assoc]

theorem Experiment.marginal (e : Experiment A Ω) (hi : i ∈ box n) (hw : n+m ≤ R) :
    Marginal e.law v i m R := by
  intro y
  have h := (e.shown v R).law (fun x => if Reflect.slice i m x = y then (1:ℝ) else 0)
  simp only [read_inside (window_box hi hw),mul_ite,mul_one,mul_zero,← sum_filter] at h
  rw [← h]
  simpa only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using
    (e.shown (v+i) m).law (fun x => if x = y then (1:ℝ) else 0)

variable [MeasurableSpace A] {p : Letters A} {κ : ℝ} {ι : Type*} {l : Filter ι} {q : ι → Table A}

omit [Nonempty A] in
theorem Arrives.floor (h : Arrives l q p) (hp : Lower p κ) (hκ : 0 < κ) (v : Site) (R : ℕ) :
    ∀ᶠ j in l, ∀ x, 0 < q j v R x ∧ |log (q j v R x)| ≤ ((box R).card:ℝ)*|log κ|+1 := by
  refine eventually_all.mpr fun x => ?_
  have hx := (pow_pos hκ _).trans_le (hp.entries (box R) x)
  have hm := Real.log_le_log (pow_pos hκ _) (hp.entries (box R) x)
  rw [Real.log_pow] at hm
  have hu : entries p (box R) x ≤ 1 := measureReal_le_one
  have h₀ : |log (entries p (box R) x)| ≤ ((box R).card:ℝ)*|log κ| := by
    rw [abs_of_nonpos (Real.log_nonpos hx.le hu)]
    linarith only [hm,mul_le_mul_of_nonneg_left (neg_abs_le (log κ))
      (Nat.cast_nonneg (α := ℝ) (box R).card)]
  have ht := (Real.continuousAt_log hx.ne').tendsto.comp (h v R x)
  filter_upwards [(h v R x).eventually_const_lt hx,ht.abs.eventually_lt_const
    (h₀.trans_lt (lt_add_one _))] with j h₁ h₂
  exact ⟨h₁,h₂.le⟩

omit [Nonempty A] in
theorem Arrives.ratio (h : Arrives l q p) (hp : Lower p κ) (hκ : 0 < κ) (v : Site) (R : ℕ) :
    ∀ᶠ j in l, (∀ x, 0 < q j v R x) ∧
      ∀ x z, -(2*(((box R).card:ℝ)*|log κ|+1)) ≤ log (q j v R x / q j v R z) := by
  filter_upwards [h.floor hp hκ v R] with j hj
  refine ⟨fun x => (hj x).1,fun x z => ?_⟩
  rw [Real.log_div (hj x).1.ne' (hj z).1.ne']
  linarith only [(abs_le.mp (hj x).2).1,(abs_le.mp (hj z).2).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
