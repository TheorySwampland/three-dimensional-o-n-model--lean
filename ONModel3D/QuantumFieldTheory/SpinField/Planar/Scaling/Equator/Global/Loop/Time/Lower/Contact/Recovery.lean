module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Probes
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Finiteness for all bounded strict enlargements of a disk test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- Interior trials on two strictly separated bounded windows.
Allowing an empty left probe gives the disk trial as a special case. -/
def Recovery (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {s : ℝ} {x : ℕ → ℝ}, Tendsto x U (𝓝 s) →
    ∀ {L R : Set ℂ}, IsOpen L → Sweep.Window L → IsOpen R → Sweep.Window R →
      Disjoint (closure R) (closedBall 0 (exp s) ∪ closure L) →
      Light.Strong (Light.mesh U) ((test t ω R).joint (joint t x ω L)) Ω
        (M R) (join (M (ball 0 (exp s))) (M L))

private theorem gap {R : Set ℂ} (hw : Sweep.Window R)
    (hd : Disjoint (closure R) (closedBall 0 (exp s)))
    (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) :
    ∃ d : ℝ, 0 < d ∧ ∀ i n,
      ∀ p ∈ test t ω R i 0, ∀ q ∈ center t (fun _ => s) ω i n,
        exp (t i)*d ≤ ‖position (ω i) p - position (ω i) q‖ := by
  have hs : closedBall 0 (exp s) ⊆ (closure R)ᶜ :=
    fun _ hh h => Set.disjoint_left.mp hd h hh
  obtain ⟨d,hd',hc⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open
    isClosed_closure.isOpen_compl hs
  rw [cthickening_closedBall hd'.le (exp_pos _).le] at hc
  refine ⟨d,hd',fun i _ p hp q hq => ?_⟩
  obtain ⟨z,hz,he⟩ := (mem_sites (hw.magnify (exp_pos (t i))).bounded).mp hp
  have hz' : d + exp s ≤ ‖z‖ := by
    by_contra! hh
    exact hc (mem_closedBall.mpr (by simpa using hh.le)) (subset_closure hz)
  have h₁ : ‖position (ω i) q‖ < exp (t i)*exp s := by
    simpa only [mem_ball,dist_zero_right] using
      (mem_sites (isBounded_ball (x := (0:ℂ)) (r := exp (t i)*exp s))).mp hq
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [← he,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  linarith only [h₁,mul_le_mul_of_nonneg_left hz' (exp_pos (t i)).le]

theorem Recovery.finite (hp : Recovery Ω M t U) (hΩ : ‖Ω‖ = 1)
    (ht : Tendsto t U atTop) {R : Set ℂ} (hr : IsOpen R) (hw : Sweep.Window R)
    {r : ℝ} (hr' : 0 < r) (hd : Disjoint (closure R) (closedBall 0 r)) :
    FiniteInfo Ω (M R) (M (ball 0 r)) := by
  obtain ⟨s,rfl⟩ : ∃ s : ℝ, exp s = r := ⟨log r,exp_log hr'⟩
  obtain ⟨ω,hω⟩ := ae_mem_cell.exists
  let w : ℕ → Circle × ℂ := fun _ => ω
  have hi := hp w (fun _ => hω) (tendsto_const_nhds (x := s))
    isOpen_empty ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩ hr hw
    (by rwa [closure_empty, union_empty])
  have he : joint t (fun _ => s) w ∅ = center t (fun _ => s) w := by
    funext i n
    simp [joint,center,magnify]
  rw [he] at hi
  obtain ⟨K,hk⟩ := size t w hw
  obtain ⟨d,hd',ha⟩ := gap hw hd t w
  refine Light.finite (a := fun i => test t w R i 0) (C := center t (fun _ => s) w)
    hΩ (tendsto_exp_atTop.comp ht) hd' w (R := K) (.of_forall hk) ?_
    (hi.mono le_rfl (le_join_left _ _))
  filter_upwards with i
  filter_upwards [Plane.Limit.eventually_layer (center t (fun _ => s) w i 0)] with n hn
  exact ⟨hn,ha i n⟩

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
