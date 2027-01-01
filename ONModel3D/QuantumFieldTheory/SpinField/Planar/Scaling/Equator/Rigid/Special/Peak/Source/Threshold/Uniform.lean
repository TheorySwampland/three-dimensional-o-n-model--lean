module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the physical gate only after fixing the window and
probe. The scalar response estimate is then needed on a compact
family of centers and units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

open Final.Raw (gateAt)
open Final.Raw.Profile (span)
variable {ω g : Point 2 → ℝ} {m d α H E : ℝ}

open Final (Scene Rates series)
open Compare (Uniform Deep CompactGate)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {scene : Scene hν hS hp} {O : Set (FieldLaw 2)} {r : Rates}

theorem units (s : Scene hν hS hp) (r : Rates) (hr : 0 < r.b_f) (K : ℝ) :
    s.Deep fun z => log (large K) ≤ r.b_f*s.depth z.L z.R z.j/100 := by
  apply s.deep
  intro z hz ht _
  have h := Peak.Curvature.tendsto_atStep hz ht
  exact ((h.const_mul_atTop hr).atTop_div_const (by norm_num : (0:ℝ)<100)).eventually_ge_atTop _

theorem ready (scene : Scene hν hS hp) (r : Rates) {z : Peak.Sample}
    (hz : scene.Valid z) (hn : scene.threshold ≤ z.depth) :
    Ready (scene.frame r z.L z.R z.j) (scene.window r z.L z.R z.j) := by
  refine ⟨hν,?_,(Final.Scene.interior hz hn).2.2,exp_pos _⟩
  unfold Final.Scene.frame Final.Scene.window Lattice.Window.shrink
  dsimp only
  positivity

theorem compact_gate (h : Final.Moment.SmallGate scene) :
    Uniform scene (CompactGate scene) := by
  obtain ⟨C₀,h₀,δ,hδ,O,ho,hf,h⟩ := h
  refine ⟨δ,hδ,C₀,h₀,O,ho,hf,?_⟩
  intro r hr K hk
  refine Eventually.of_forall fun n => ?_
  obtain ⟨W⟩ := Motion.window_bound n
  obtain ⟨K',hK',hs⟩ := circle hk n
  have h₁ := hk.trans hK'
  obtain ⟨A,ha⟩ := side h₁
  obtain ⟨α,hα,L,hl⟩ := units scene r hr.field.1 K'
  obtain ⟨C,hC,hc⟩ := split_exists
  obtain ⟨H,hH,hh⟩ := modulus
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds W.gap),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (lt_min ha.positive (by norm_num : (0:ℝ) < 1/100)))] with d hd he hd'
  intro η hη
  let D := total K' C (charge K' d H)
  have hd₀ : 0 < D := total_pos h₁ hC (charge_pos h₁ hd hH)
  have hu := volume_pos K'
  have hv := div_pos hη (mul_pos hd₀ hu)
  obtain ⟨R,hR,N,ξ,hξ,hp⟩ := h r hr (large K') (h₁.trans (large_le h₁)) _ hv
  have hR' := zero_lt_one.trans_le hR
  filter_upwards [narrow h₁ hR' n] with ε hε
  refine ⟨max (max N L) scene.threshold,min ξ α,lt_min hξ hα,?_⟩
  intro z hz hz' hn hw t ht σ hσ b hb
  have hn' := le_max_left _ _ |>.trans hn
  have ht' := hl z hz ((le_max_right ..).trans hn') (hw.trans (min_le_right ..))
  have hv' := hp z hz hz' ((le_max_left ..).trans hn') (hw.trans (min_le_left ..))
  have hy := ready scene r hz ((le_max_right ..).trans hn)
  refine (integral (hs σ hσ) ha ht ⟨hd,hd'.le⟩ ht' hR' hε.2 hb W he.le hC hc hH hh
      (mul_nonneg hv.le (sq_nonneg (scene.size z))) ?_ hy).trans_eq ?_
  · intro B ρ L c x hr hg
    exact hv' B ρ L c x hr hg.unit hg.narrow hg.span hg.origin hg.mark
  change D * (η / (D * volumeCost K') * scene.size z ^ 2) * volumeCost K' = _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
