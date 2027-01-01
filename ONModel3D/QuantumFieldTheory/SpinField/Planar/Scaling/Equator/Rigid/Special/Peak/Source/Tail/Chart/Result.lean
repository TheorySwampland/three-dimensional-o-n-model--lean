module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The estimates give uniform exhaustion of the tested lattice
sample before taking the logarithmic probe and angular limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

def chartBox (R : ℝ) : Set Coordinates := {p | ‖(p.1.2,p.2)‖ ≤ R}

theorem chartBox_measurable (R : ℝ) : MeasurableSet (chartBox R) :=
  measurableSet_le (by fun_prop) measurable_const

theorem chartBox_integral {f : Coordinates → ℝ} (hf : Integrable f measure) (R : ℝ) :
    boxIntegral R f = ∫ p in chartBox R, f p ∂measure := by
  have hi := hf.indicator (chartBox_measurable R)
  rw [box_integral_eq,← integral_indicator (chartBox_measurable R),measure,
    integral_prod _ hi,integral_prod _ hi.integral_prod_left]
  refine integral_congr_ae (.of_forall fun v => integral_congr_ae
    (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_)))
  have he : ((v,x),y) ∈ chartBox R ↔
      x ∈ Metric.closedBall 0 R ∧ y ∈ Metric.closedBall 0 R := by
    simp only [chartBox,mem_ofPred_eq,Prod.norm_def,max_le_iff,
      Metric.mem_closedBall,dist_zero_right]
  by_cases hx : x ∈ Metric.closedBall (0:Point 2) R
  · by_cases hy : y ∈ Metric.closedBall (0:Point 2) R <;> simp [gate,he,hx,hy]
  simp [gate,he,hx]

theorem chartBox_all : ⋃ R, chartBox R = univ := by
  ext p
  exact iff_of_true (mem_iUnion.mpr ⟨‖(p.1.2,p.2)‖,show ‖(p.1.2,p.2)‖ ≤ _ from le_rfl⟩)
    (mem_univ _)

theorem PowerTail.tails (hD : PowerTail u F w a τ σ n h)
    (he : Separated u P F w a τ σ t s h) (hF : Prepared u F w)
    (hu : (u : Filter ℕ) ≤ atTop) (ht : Tendsto τ u (𝓝 t))
    (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s) (hε : 0 < ε) (H : WindowBound n)
    (hh : 0 < h) (hh' : h < H.δ) :
    Tails u F w a τ σ ε n h := by
  obtain ⟨g,hg,hb⟩ := hD.dominated he hF hu ht hs hp hε H hh'
  have hm : Monotone chartBox := fun _ _ h _ hp => le_trans hp h
  have hl := tendsto_setIntegral_of_monotone chartBox_measurable hm hg.integrableOn
  rw [chartBox_all,setIntegral_univ] at hl
  intro δ hδ
  filter_upwards [Metric.tendsto_nhds.mp hl δ hδ] with R hR
  filter_upwards [hF.measured hs hp H hh hh'.le a τ ε,hb,hF.far.eventually_gt_atTop 0]
    with i hi hi' hL
  have hf := hg.mono' hi.aestronglyMeasurable hi'
  rw [sample_as_integral hL,local_univ,chartBox_integral hf,← integral_prod _ hf.integral_prod_left,
    ← integral_prod _ hf,dist_eq_norm]
  erw [← setIntegral_compl (chartBox_measurable R) hf]
  refine (norm_integral_le_of_norm_le hg.integrableOn
    (ae_restrict_of_ae hi')).trans_lt ?_
  rw [setIntegral_compl (chartBox_measurable R) hg]
  rw [dist_comm,Real.dist_eq] at hR
  exact (le_abs_self _).trans_lt hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
