module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Shift
import Mathlib.Tactic.Positivity

/-! Recover the original disk and both uniform bounds using the common normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset
open Acceleration.Register
open scoped Classical Topology
open Real (exp)
open Filter Metric
variable {m : ℕ} {H s r u δ η K : ℝ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : ℕ → Tilt A} {P : ℕ → Factor} {x : Family A}

open Packet (finite_disk)

theorem disk (h : Funded m H x (fun i => tilt (T i) (P i)) s)
    (g : Geometry m H r u δ) (hs : 0 < s)
    (hd : ∀ N, (T N).Disk η K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ s/2 ∧ Tube T ρ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.nonzero g hs)
  obtain ⟨a,ha',hδ,hf⟩ := finite_disk hd N
  let ρ := min a (s/2)
  have hρ : 0 < ρ := lt_min ha' (half_pos hs)
  have hρ' : ρ ≤ s/2 := min_le_right ..
  have hz (i : ℕ) (z : ℂ) (ht : z ∈ ball (0:ℂ) ρ) : (T i).partition z ≠ 0 := by
    rcases lt_or_ge i N with hi|hi
    · exact hf i hi z (ball_subset_ball (min_le_left ..) ht)
    exact nonzero (T i) (P i) (hN i hi z (ball_subset_ball (hρ'.trans (half_le_self hs.le)) ht))
  refine ⟨ρ,hρ,hρ',hρ,fun i _ _ ht =>
    (hd i).mean_regular ((min_le_left ..).trans hδ) (hz i) ht,?_,?_⟩
  · intro V f hf
    obtain ⟨B,c,hB,hc,hc',he⟩ := h V.card
    obtain ⟨b,hb⟩ := (window_contains V).exists
    refine ⟨B*exp (B*(s/2)) * exp (B*(ρ/2)*(b+2:ℝ)),fun x => ?_⟩
    obtain ⟨n,hn⟩ := (window_contains (StatisticalMechanics.move x V)).exists
    have hv : (StatisticalMechanics.move x V).card ≤ V.card := by simp [StatisticalMechanics.move]
    filter_upwards [he,eventually_ge_atTop (8*n),eventually_ge_atTop N] with i hi hni hiN z ht
    have hu : ‖z‖ = ρ/2 := by simpa [Metric.mem_sphere] using ht
    have hh : (z:ℂ) ∈ ball 0 (s/2) := sphere_subset_ball ((half_lt_self hρ).trans_le hρ') ht
    rw [← mean (T i) (P i) (hN i hiN z (ball_subset_ball (half_le_self hs.le) hh))]
    simpa only [hu] using hi.bound g hs hB hc hc' hni hn hv
      (a := b) ⟨x,map_subset_map.mpr hb⟩ (hf.shift x) hh
  intro p
  obtain ⟨B,c,hB,hc,hc',he⟩ := h p
  have hb := zero_lt_one.trans_le hB
  refine ⟨B*exp (B*(s/2)),B,by positivity,hb,?_⟩
  filter_upwards [he,eventually_ge_atTop 3,eventually_ge_atTop N] with i hi hni hiN n hn M hm hp f hf z ht
  rw [← mean (T i) (P i) (hN i hiN z (ball_subset_ball (hρ'.trans (half_le_self hs.le)) ht))]
  refine (hi.bound g hs hB hc hc' hn hm hp (centered n hm) hf
    (ball_subset_ball hρ' ht)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show n+2 ≤ i by omega)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
