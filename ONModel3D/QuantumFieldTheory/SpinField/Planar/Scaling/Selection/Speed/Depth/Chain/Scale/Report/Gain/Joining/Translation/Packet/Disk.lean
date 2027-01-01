module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.PriceBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One positive auxiliary disk covers all parameters, all finite domains and all sparse reference tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

theorem Funded.disk [MeasurableSingletonClass A] (h : Funded m H T s)
    (g : Geometry m H r u δ) (hs : 0 < s) (ha : ∀ N, ∀ z ∈ ball (0:ℂ) s, Smooth (T N) z)
    (hd : ∀ N, (T N).Disk η K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ s/2 ∧ Tube T ρ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.nonzero g hs ha)
  obtain ⟨a,ha',hδ,hf⟩ := finite_disk hd N
  let ρ := min a (s/2)
  have hρ : 0 < ρ := lt_min ha' (half_pos hs)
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
    simpa only [hu] using hi.bound g hs hB hc hc' (ha i) hni hn hv
      (a := b) ⟨x,map_subset_map.mpr hb⟩ (hf.shift x) hh
  intro p
  obtain ⟨B,c,hB,hc,hc',he⟩ := h p
  have hb := zero_lt_one.trans_le hB
  refine ⟨B*exp (B*(s/2)),B,by positivity,hb,?_⟩
  filter_upwards [he,eventually_ge_atTop 3] with i hi hni n hn M hm hp f hf z ht
  refine (hi.bound g hs hB hc hc' (ha i) hn hm hp (centered n hm) hf
    (ball_subset_ball hρ' ht)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show n+2 ≤ i by omega)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
