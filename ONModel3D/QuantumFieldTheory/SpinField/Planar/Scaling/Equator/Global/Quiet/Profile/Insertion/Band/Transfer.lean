module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the entire band minus its contact term to a fixed
outer wall. Only the oscillation is bounded before the projection
onto the opposite magnetic reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)

variable {F : Frame} {T : Rate F.ν} {u v C a r x w d B K E M : ℝ} {P : Pricing F.ν B}
    {z : Site} {f : Point 2 → ℝ} {H : Observable}

theorem Transition.read_packet (p : F.Transition T u v C a r x)
    (hd : F.Ready P u) (hd' : T.margin*u ≤ d) (hs : 8*d ≤ 1)
    (h : Edge K) (hK : 0 < K) (hf : PositiveSource f B)
    (he : F.Oscillation z u f E) (ho : F.Clear d z H M) :
    |F.through z f (F.packet u v z f) H (T.margin*u)| ≤
      (P.A + transferCost P.A P.C 1) * T.bandPrice C a r u (d/64) x B (F.loss u B K E) * M := by
  have g := p.prepared
  have hu := hd.positive
  have hh : u ≤ T.margin*u := by linarith only [T.margin_mul hu.le,hu]
  have hl := hd.segment hh hd' hs
  have hw := hl.start.trans_le hd'
  have hB := (hf.range 0).1.trans (hf.range 0).2
  have he' := loss_nonneg hd.smooth hu hB hK (he.nonneg hu)
  have hy := T.bandPrice_nonneg (r := r) (x := x) p.cost p.size hu
    (show 0 < d/64 by positivity) hB he'
  refine hl.transfer P.free P.field P.wall hf (packet_bounded g.scalar.bounded u v z f)
    (dependsOn_box_mono (covers_margin g.room T) (packet_support g.inner_scalar v z f)) ho
    (p := 1) (by constructor <;> norm_num) hy ?_
  intro y hY
  have h₀ := hl.start.trans_le hY.1
  have h₁ : y/64 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith only [hs,hY.2]⟩
  have h₂ : 64*(T.E.c:ℝ)*u ≤ y/64 := by
    rw [← T.margin_eq]
    exact div_le_div_of_nonneg_right hY.1 (by norm_num)
  refine (p.packet_price hd.smooth h hK hd.resolution hf he h₁ h₂).trans ?_
  have hq : 1 ≤ d/y := (one_le_div h₀).mpr hY.2
  have hv := T.bandPrice_scale (r := r) (x := x) p.cost p.size hu
    (show 0 < d/64 by positivity) hB he' hq
  rw [show d/64/(d/y) = y/64 by field_simp] at hv
  rwa [rpow_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
