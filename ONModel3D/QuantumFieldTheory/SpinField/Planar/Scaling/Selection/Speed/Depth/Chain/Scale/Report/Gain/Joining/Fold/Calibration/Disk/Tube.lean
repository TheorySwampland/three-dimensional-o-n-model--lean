module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Growth
import Mathlib.Tactic.Positivity

/-! Obtain one nonvanishing disk, with a uniform bound for translates and a sparse bound at growing distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {T : ℕ → Tilt A} {x : MarkedTable A} [MeasurableSingletonClass A]
variable {K η : ℝ}

theorem Funded.disk (h : Funded m H x T s)
    (geo : Geometry m H r u δ) (hs : 0 < s)
    (hd : ∀ N, (T N).Disk η K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ s/2 ∧ Tube T ρ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.nonzero geo hs)
  obtain ⟨a,ha,hδ,hf⟩ := Packet.finite_disk hd N
  let ρ := min a (s/2)
  have hρ : 0 < ρ := lt_min ha (half_pos hs)
  have hρ' : ρ ≤ s/2 := min_le_right ..
  have hz (i : ℕ) (z : ℂ) (ht : z ∈ ball (0:ℂ) ρ) : (T i).partition z ≠ 0 := by
    rcases lt_or_ge i N with hi|hi
    · exact hf i hi z (ball_subset_ball (min_le_left ..) ht)
    exact hN i hi z (ball_subset_ball (hρ'.trans (half_le_self hs.le)) ht)
  refine ⟨ρ,hρ,hρ',hρ,fun i _ _ ht =>
    (hd i).mean_regular ((min_le_left ..).trans hδ) (hz i) ht,?_,?_⟩
  · intro V f hf
    obtain ⟨B,c,hB,hc,hc',he⟩ := h V.card
    obtain ⟨b,hb⟩ := (window_contains V).exists
    refine ⟨B*exp (B*(s/2)) * exp (B*(ρ/2)*(b+2:ℝ)),fun x => ?_⟩
    obtain ⟨n,hn⟩ := (window_contains (StatisticalMechanics.move x V)).exists
    have hv : (StatisticalMechanics.move x V).card ≤ V.card := by simp [StatisticalMechanics.move]
    filter_upwards [he,eventually_ge_atTop (8*n)] with i hi hni z ht
    have hu : ‖z‖ = ρ/2 := by simpa [Metric.mem_sphere] using ht
    have hh : (z:ℂ) ∈ ball 0 (s/2) := sphere_subset_ball ((half_lt_self hρ).trans_le hρ') ht
    simpa only [hu] using hi.bound geo hs hB hc hc' hni hn hv
      (a := b) ⟨x,map_subset_map.mpr hb⟩ (hf.shift x) hh
  intro p
  obtain ⟨B,c,hB,hc,hc',he⟩ := h p
  have hb := zero_lt_one.trans_le hB
  refine ⟨B*exp (B*(s/2)),B,by positivity,hb,?_⟩
  filter_upwards [he,eventually_ge_atTop 3] with i hi hni n hn M hm hp f hf z ht
  refine (hi.bound geo hs hB hc hc' hn hm hp (Translation.centered n hm) hf
    (ball_subset_ball hρ' ht)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show n+2 ≤ i by omega)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
