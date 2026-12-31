module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Path.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Mobius.Rule

/-! Both kinds of elementary rotation act on every source vector.
The polar rotation preserves the base disk. For a small tilt the
outer disk, too, is transported by the same Möbius map. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric Real
open Refined.Latitude (belt widths)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Cell (envelope)
open Loop.Ratio (radius)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {θ : ℝ}

theorem turn_frame (ht : θ ∈ belt) (w : Circle) : Sleeve (moved θ (Path.turn w)) := by
  have he (r : ℝ) (hr : r ∈ widths) : moved θ (Path.turn w) r = pattern θ r := by
    unfold moved Path.turn
    rw [normal_turn _ (orbit_pos (z := (θ,r)) ⟨ht,hr⟩) w,turn_pattern]
  have hw := pattern_sleeve ht
  refine ⟨fun r hr => ?_,fun r hr => ?_,fun r hr => ?_,fun r hr => ?_,fun r hr s hs h => ?_⟩
  · rw [he r hr]; exact hw.opened r hr
  · rw [he r hr]; exact hw.inner r hr
  · rw [he r hr]; exact hw.outer r hr
  · rw [he r hr]; exact hw.circles r hr
  rw [he s hs,he r hr]
  exact hw.strict r hr s hs h

theorem supplied (hg : Corner.Rotations G ξ) (T : ℝ) : Supplied G (ξ T) := by
  intro θ ht φ f hs
  obtain ⟨U,hu,hv,hh⟩ := hs.motion hg
  refine ⟨hs.height,?_,?_,?_,U,hu,hv T,hh⟩
  · cases hs with
    | turn w => exact turn_frame ht w
    | tip ha => exact Mobius.sleeve ht ha
  · intro r hr
    cases hs with
    | turn w =>
      change OpenChart (normal _ (fun z => (w:ℂ)*z))
      rw [normal_turn _ (orbit_pos (z := (θ,r)) ⟨ht,hr⟩) w]
      exact turn_chart w
    | tip ha => exact Mobius.chart ht hr ha
  intro r hr
  cases hs with
  | turn w =>
    change ∃ F, Ruler _ (normal _ (fun z => (w:ℂ)*z)) F
    rw [normal_turn _ (orbit_pos (z := (θ,r)) ⟨ht,hr⟩) w]
    exact turn_rule (ratio_mem (z := (θ,r)) ⟨ht,hr⟩) w
  | tip ha => exact Mobius.rule ht hr ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
