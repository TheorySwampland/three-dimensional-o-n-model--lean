module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Direction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A highly boosted time heat converges to a null heat. Under
the same boost its conjugate converges to the opposite null heat.
The time exchange identity then gives exact commutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable {A B : ℝ → H →L[ℂ] H}

/-- The two conjugated time motions at reciprocal boost factors. -/
def Boosts (J : Conjugation H) (l : Flow (Motion H)) (p A B : ℝ → H →L[ℂ] H) : Prop :=
  ∀ r > (0:ℝ), ∃ W : Motion H, (∀ d x, W (l d x) = l d (W x)) ∧
    (∀ s > 0, ∀ x, W (p (r*s) x) = A s (B (r*(r*s)) (W x))) ∧
    (∀ t > 0, ∀ x, W (dual J p (r*t) x) = dual J A (r*(r*t)) (dual J B t (W x)))

private theorem boost_exchange (hh : Heats J l p) (h : Boosts J l p A B)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (x : H) :
    A s (B (r*(r*s)) (dual J A (r*(r*t)) (dual J B t x))) =
      l (log (1+r*s*(r*t))) (dual J A (r*(r*t)) (dual J B t
        (A s (B (r*(r*s)) (l (log (1+r*s*(r*t))) x))))) := by
  obtain ⟨W,hW,h₁,h₂⟩ := h r hr
  obtain ⟨y,rfl⟩ := W.surjective x
  have he : p (r*s) (dual J p (r*t) y) =
      l (log (1+r*s*(r*t))) (dual J p (r*t) (p (r*s) (l (log (1+r*s*(r*t))) y))) :=
    hh.exchange _ _ (by positivity) (by positivity) _
  have hu := congrArg W he
  rwa [h₁ s hs,h₂ t ht,hW,h₂ t ht,h₁ s hs,hW] at hu

theorem dilation_moving (hh : Heats J l p) {ι : Type*} {u : Filter ι} {q : ι → ℝ} {Y : ι → H}
    (hq : Tendsto q u (𝓝 0)) (hy : Tendsto Y u (𝓝 y)) :
    Tendsto (fun i => l (q i) (Y i)) u (𝓝 y) := by
  have h := ((hh.dilation y).tendsto _).comp hq
  rw [l.zero,show (1 : Motion H) y = y from rfl] at h
  refine h.congr_dist ?_
  have hv := (tendsto_const_nhds (x := y)).dist hy
  rw [dist_self] at hv
  refine hv.congr fun i => ?_
  rw [Function.comp_apply,dist_eq_norm,dist_eq_norm,← map_sub,(l _).norm_map]

private theorem small_time (hs : 0 < s) :
    Tendsto (fun r : ℝ => r*(r*s)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_mul] using! hr.mul (hr.mul_const s)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_pos hr (mul_pos hr hs)

theorem Boosts.commutes (h : Boosts J l p A B) (hh : Heats J l p) (hf : Split p A B)
    (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) (x : H) :
    A s (dual J B t x) = dual J B t (A s x) := by
  have hc : Tendsto (fun r : ℝ => log (1+r*s*(r*t))) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,add_zero,Real.log_one] using!
      (((hr.mul_const s).mul (hr.mul_const t)).const_add 1).log (by norm_num)
  have hv := (hf.first.conjugate J).toInitial
  have h₁ := (A s).continuous.tendsto _ |>.comp
    (hf.second.moving (small_time hs) ((hv.strong (dual J B t x)).comp (small_time ht)))
  have h₂ := dilation_moving hh hc <| hv.moving (small_time ht) <|
    (dual J B t).continuous.tendsto _ |>.comp <| (A s).continuous.tendsto _ |>.comp <|
      hf.second.moving (small_time hs) (dilation_moving hh hc (tendsto_const_nhds (x := x)))
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (boost_exchange hh h hr hs ht x).symm

theorem opposite_commutes
    (h : ∀ s > 0, ∀ t > 0, ∀ x, A s (dual J B t x) = dual J B t (A s x))
    (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) (x : H) :
    B s (dual J A t x) = dual J A t (B s x) := by
  simpa only [dual,J.push_apply,J.twice] using (congrArg J.act (h t ht s hs (J.act x))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
