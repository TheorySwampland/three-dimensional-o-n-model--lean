module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The disk exterior estimate survives the thermodynamic limit with the same two constants at every temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound

open Filter MeasureTheory StatisticalMechanics Metric
open Equator.Window.Pulse.Tube.Box (outside_eq)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Equator.Plane (layer)

namespace Round

theorem exterior_le (β : Length.Band) (r w M : ℝ) (hw : 0 < w)
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop, ∀ {P Q : Finset Sweep.Site},
      P ⊆ layer n → Q ⊆ layer n → (∀ i ∈ P, ‖position ω i‖ ≤ r) →
      (∀ i ∈ Q, r+w ≤ ‖position ω i‖) → info (Surface.record β n) ∅ P Q ≤ M) :
    exteriorCost (Surface.entropy β) (ball 0 r) (ball 0 (r+w)) ≤ M := by
  have hi := window_ball 0 r
  have ho := window_ball 0 (r+w)
  have h₁ := integrable_sites (Surface.entropy β) hi
  have h₂ := integrable_sites (Surface.entropy β) ho
  have h₃ := integrable_sites (Surface.entropy β) (ho.sdiff hi)
  have h₁₂ : Integrable (fun ω => Surface.entropy β (sites ω (ball 0 r)) +
      Surface.entropy β (sites ω (ball 0 (r+w)))) UniqueCFT.Entropy.Sweep.law := h₁.add h₂
  unfold exteriorCost Sweep.average
  rw [← integral_add h₁ h₂,← integral_sub h₁₂ h₃]
  refine (integral_mono_ae (h₁₂.sub h₃) (integrable_const M) (Eventually.of_forall fun ω => ?_)).trans_eq
    (by simp)
  let P := sites ω (ball 0 r)
  let K := sites ω (ball 0 (r+w))
  have hp : P ⊆ K :=
    sites_mono ho.bounded (ball_subset_ball (le_add_of_nonneg_right hw.le)) ω
  rw [Pi.sub_apply,sites_sdiff ho.bounded hi.bounded]
  have hb := Surface.partition β
  apply le_of_tendsto (((hb.read P).add (hb.read K)).sub (hb.read (K \ P)))
  filter_upwards [h ω,hb.grow.eventually_ge_atTop K,hb.finite] with n hn hk hf
  rw [← outside_eq hf hp hk]
  refine hn (hp.trans hk) Finset.sdiff_subset ?_ ?_
  · intro i hi'
    exact (show ‖position ω i‖ < r by
      simpa only [mem_ball,dist_zero_right] using (mem_sites hi.bounded).mp hi').le
  · intro i hi'
    have he : position ω i ∉ ball 0 (r+w) :=
      fun hm => (Finset.mem_sdiff.mp hi').2 ((mem_sites ho.bounded).mpr hm)
    simpa only [mem_ball,dist_zero_right,not_lt] using he

end Round

theorem round (a : Input) :
    ∃ C d : ℝ, ∀ β : Length.Band, DiskExterior (Surface.entropy β) C d := by
  obtain ⟨K,hK,hA⟩ := a.amplitude
  obtain ⟨C,hC,hB⟩ := Surface.Square.blocked a.block
  let G := 5 * 1028 ^ 2 * C + 7 * (K * (1 + 2 * (5 * 1028 ^ 2 * C)))
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨8*G,800,fun β r w hr hw hw' => ?_⟩
  apply Round.exterior_le β r w _ hw
  intro ω
  let F : Equator.Loop.Time.Bound.Round.Frame := ⟨ω,r,hr.le⟩
  let e := w/4
  have he : 192 < e := by unfold e; linarith only [hw']
  have h2 : 0 ≤ 2*e := by unfold e; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (F.extent (18 * (F.size + e))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((F.grow le_rfl).extent (18 * ((F.grow le_rfl).size + e))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((F.grow h2).extent (18 * ((F.grow h2).size + e)))] with n hn hn₀ hn₂
  intro P Q hp hq hP hQ
  have hs := Round.separated F he hC (hB β n)
    hK (fun Z A B T => hA β n Z A B T) h2 hn hn₀ hn₂ (Finset.empty_subset _)
    (by simpa using hp) (by simpa using hq) (fun i hi => sub_nonpos.mpr (hP i hi))
    (fun i hi => by
      change 4*(w/4) ≤ ‖position ω i‖ - r
      linarith only [hQ i hi])
  have hsize : F.size / e = 8 * (r/w) := by
    change 2*r / (w/4) = _
    field_simp
    norm_num
  rw [hsize] at hs
  refine hs.trans ?_
  change G * (1 + 8 * (r/w)) ≤ _
  linarith only [hG]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound
end
