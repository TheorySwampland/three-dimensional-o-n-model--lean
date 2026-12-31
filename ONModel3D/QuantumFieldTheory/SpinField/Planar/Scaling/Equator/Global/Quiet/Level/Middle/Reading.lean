module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Bracket
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Ring

/-! Remove the old frontier before applying the local comparison.
The two meridian cuts are plane sections of the same unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip
open Loop (patch)
open Refined.Cell (Seam rim_union rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped RealInnerProductSpace ENNReal Pointwise
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {a : Axis}
    {θ r q w t u h d L k : ℝ} {B : ℝ × ℝ → ℝ≥0∞}

local notation "𝓜" => planeNet G.net

theorem meridian_continuous (θ : ℝ) : Continuous (fun z => meridianNormal θ (stereo z)) :=
  (continuous_const.mul ((PiLp.continuous_apply 2 _ (1 : Fin 3)).comp stereo_continuous)).sub
    (continuous_const.mul ((PiLp.continuous_apply 2 _ (0 : Fin 3)).comp stereo_continuous))

theorem meridian_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (θ t : ℝ) :
    Seam 𝓜 {z | meridianNormal θ (stereo z) = t} := by
  let v := triple (-sin θ) (cos θ) 0
  have hv : v ≠ 0 := by
    intro h
    have ha : -sin θ = 0 := congrArg (fun y : Space => y 0) h
    have hb : cos θ = 0 := congrArg (fun y : Space => y 1) h
    have he := sin_sq_add_cos_sq θ
    rw [neg_eq_zero.mp ha,hb] at he
    norm_num at he
  have he (y : Space) : ⟪v,y⟫ = meridianNormal θ y := by
    rw [dot,Matrix.vec3_dotProduct]
    simp only [v,triple_zero,triple_one,triple_two,meridianNormal]
    ring
  simpa only [he] using spherical m hr hv t

theorem view_open (hz : (θ,r) ∈ patch) (q h d t : ℝ) : IsOpen (view θ r q h d t) :=
  (tube_open hz _ _).union (((tube_open hz _ _).inter (horizontal_open (q/4))).inter
    ((isOpen_lt continuous_const (meridian_continuous θ)).inter
      (isOpen_lt (meridian_continuous θ) continuous_const)))

theorem view_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hz : (θ,r) ∈ patch)
    (q h d t : ℝ) : Seam 𝓜 (frontier (view θ r q h d t)) := by
  refine rim_union m (tube_rim m hz _ _) (rim_inter m
    (rim_inter m (tube_rim m hz _ _) (horizontal_rim m hr (q/4))) ?_)
  change Seam 𝓜 (frontier ({z | first q r < meridianNormal θ (stereo z)} ∩
    {z | meridianNormal θ (stereo z) < t}))
  exact rim_inter m ((meridian_rim m hr θ _).mono m
    (fun _ e => Eq.symm (frontier_lt_subset_eq continuous_const (meridian_continuous θ) e))
      isClosed_frontier)
    ((meridian_rim m hr θ _).mono m
      (fun _ e => frontier_lt_subset_eq (meridian_continuous θ) continuous_const e) isClosed_frontier)

theorem Pass.read (p : Pass a θ r q w t u h d L k)
    (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hb : Rail.Pays x 𝓜 (4*w) w (L*d) (L*d) 1 B) (hu : t ≤ u) :
    chargeAt x (𝓜 (view θ r q h d t)) (𝓜 (view θ r q h d u))
      (𝓜 (remote (θ,r) h d)) ≤ B (θ,r) := by
  have hz : (θ,r) ∈ patch := ⟨p.loc.angle,p.loc.radius⟩
  have hi : view θ r q h d t ⊆ view θ r q h d u := view_mono hu
  have hd : Disjoint (view θ r q h d u) (remote (θ,r) h d) := by
    refine disjoint_left.mpr fun z he hn => ?_
    obtain ⟨s,ht,hh⟩ := (mem_tube_altitude p.loc.angle p.loc.radius).mp
      (view_tube p.step.time.le he)
    exact hh.not_ge ((remote_altitude p.loc.angle p.loc.radius hn).2 s ht)
  have ho : IsOpen (remote (θ,r) h d) :=
    (((Physical.arc_nested _ _).opened (ratio_mem hz)).sdiff isClosed_closure).smul₀
      (orbit_pos hz).ne'
  have hp := view_open hz q h d t
  have hv := view_open hz q h d u
  rw [gain_join m hp hv hi (view_rim m hr hz _ _ _ _)]
  exact hb _ hz _ _ _ _ _ hp ho (hv.sdiff isClosed_closure)
    (disjoint_left.mpr fun _ ht hn => hn.2 (subset_closure ht))
    (hd.mono_left hi) (hd.mono_left sdiff_subset) p.bracket

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
