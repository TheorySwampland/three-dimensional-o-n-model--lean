module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sensors
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The geometric bound is uniform over the physical sensor selected at each layer. It is independent of the number of legs, the derivative order and the eventual accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Critical Reference Filter Finset Real MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open Mesh.Root.Block (width width_pos center)
open Survey (Index span thickness shell referenceMass surface centerMark)
open Contact (Parcel)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Equator.Window.Ramp.Budget.Trial.Relay (turn FirstRate)
open Chain.Scale.Report.Gain (Trace.half Trace.flips_covariant)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j L n : ℕ} {ν : State}
    {P : Sensor (A × Tag.Bits) 0 L} {K : Channel (width m) (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm A} {w : List Signal.Mark}
    {α C W M ζ : ℝ}
local notation "Ω" => SpinConfiguration 2
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
variable [MeasurableSpace A] [MeasurableSingletonClass A]
open Meet.Mixing (mean)
open Meet.Calibration (normalized)
open Survey (panel observedAt outcome)
local notation "R₀" => referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)
local notation "marker" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

variable {ψ : RealTest} {e : Tag.Gain} {freq τ : ℝ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}

set_option maxHeartbeats 1800000 in
theorem uniform (ha : Growth ν α C) (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e freq τ) (hm : 1 < width m) (hg : 8 ≤ g) (hz : 0 < ζ)
    (hs : Exchange.Sensors ν ψ e freq τ hc (bits β) q l N) :
    ∃ B ≥ (1:ℝ), ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
      ∀ w : List Signal.Mark, Parcel m g 0 j K w →
        let T := panel K (shell m g (thickness 4 j)) marker w
        let p := mean (q s (-(j:ℤ))) T.sites
        ∀ o ∈ T.atoms, ∀ i ∈ T.legs, |T.score p o i| ≤ B := by
  obtain ⟨W,hW,hw⟩ := Equator.Window.Ramp.Budget.Trial.Wired.first_of_twist ha
    Current.bounded_twist
  obtain ⟨L₀,hL₀,M,hM,hpair⟩ := Magnet.source_pair ha.free Current.bounded_twist hf hm hg
    (by norm_num : (0:ℝ) < 1) 0 K
  obtain ⟨d,hd⟩ := eventually_atTop.mp (hpair.and (eventually_ge_atTop 4))
  have h₀ := zero_le_one.trans hW
  have h₁ := zero_le_one.trans hM
  have hC := ha.constant_pos
  refine ⟨amount m g W C M+1,le_add_of_nonneg_left (by unfold amount rangePrice; positivity),d,?_⟩
  filter_upwards [hs L₀] with s hs' j hj w hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  obtain ⟨hpair',hj'⟩ := hd j hl
  obtain ⟨L,hL,P,_,_,_,hP⟩ := hs' (j-1) (by omega)
  have hh : 4 ≤ thickness 4 j := (hj'.trans (le_max_right 1 j)).trans
    (le_self_pow₀ (le_max_left ..) (by decide : 4 ≠ 0))
  have hL' := hL₀.trans hL
  have ht₀ := hpair' P hL hP.admissible hp
  simp only [one_mul] at ht₀
  have hb := score ha hP.covariant hL' hW hM (fun n h => hw 0 L n hL' h)
    hm hg hh hp hc hP.repeated hz ht₀
  rw [hP.draw,Nat.sub_add_cancel (show 1 ≤ j by omega)] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
