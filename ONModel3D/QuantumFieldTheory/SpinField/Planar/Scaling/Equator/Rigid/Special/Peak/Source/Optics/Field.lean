module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A round length gives a smooth positive background. Truncating
at increasing Euclidean radii leaves every bounded chart unchanged
eventually, including its local Lipschitz estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_mem cut_zero cut_smooth)
open Motion (Round)
open scoped Topology ContDiff

def intensity (d : ℝ) (L : Point 2 → ℝ) (x : Point 2) := exp (-d*L x)

variable {u : Ultrafilter ℕ} {d : ℝ} {L f : Point 2 → ℝ}

theorem whole (hd : 2 ≤ d) (hl : Round L) : Whole (intensity d L) := by
  have hi : Decay.Optical id (fun _ => 1) :=
    Decay.optical_of_inverse 0 id measurable_id measurable_const
      (fun _ _ => ⟨one_pos,rfl⟩) ⟨0,by simp⟩
  exact hi d hd L L hl (by simp)

theorem smooth (hl : Round L) : ContDiff ℝ 1 L := by
  have hq : ContDiff ℝ ∞ quadratic := Equator.Quiet.Sphere.smooth_radius.div_const _
  have hb : ContDiff ℝ ∞ Motion.base := (contDiff_const.add hq).log
    (fun x => (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg x)).ne')
  simpa only [Pi.sub_apply,sub_add_cancel] using (hl.1.add hb).of_le (by simp : (1:ℕ∞ω) ≤ ∞)

def window (f : Point 2 → ℝ) (i : ℕ) (x : Point 2) := f x * cut (i+1) x

theorem Whole.applied (h : Whole f) (hf : 0 ≤ f) :
    ∃ B, ∀ i, Decay.Applied B (window f i) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,fun i => ?_⟩
  have hb (x) : |window f i x| ≤ B * Decay.density x := by
    rw [window,abs_mul,abs_of_nonneg (cut_mem _ x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cut_mem _ _).2).trans (h.bound x)
  have hm := h.measurable.mul (cut_smooth (i+1)).continuous.measurable
  refine ⟨⟨⟨h.size,hB,h.fixed,fun j => Fin.elim0 j,hm,hb⟩,
    4*((i:ℝ)+1),h.size,hB,h.fixed,fun j => Fin.elim0 j,?_,hm,fun x =>
      (hb x).trans (mul_le_of_le_one_right hB.le (Decay.unit _))⟩,fun x =>
        mul_nonneg (hf x) (cut_mem _ _).1⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun ht => hx (mul_eq_zero_of_right _ (cut_zero (by positivity) ht.le))

theorem window_tracks (hu : (u : Filter ℕ) ≤ atTop) (hf : Continuous f) :
    Cloud.tracks u (window f) f := by
  intro x p hp
  refine ((hf.tendsto x).comp hp).congr' ?_
  filter_upwards [hp.norm.eventually_le_const (lt_add_one _),
    (tendsto_natCast_atTop_atTop.mono_left hu).eventually_ge_atTop ‖x‖] with i hi hi'
  rw [window,cut_one (by positivity) (hi.trans (add_le_add hi' le_rfl)),mul_one]
  rfl

theorem window_varies (hu : (u : Filter ℕ) ≤ atTop) (hf : ContDiff ℝ 1 f)
    {x : Point 2} {p : ℕ → Point 2} (hp : Tendsto p u (𝓝 x)) :
    Cloud.Varies u (window f) p := by
  obtain ⟨K,s,hs,hk⟩ := (hf.contDiffAt (x := x)).exists_lipschitzOnWith
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨1,one_pos,K,K.coe_nonneg,r/68,by positivity,?_⟩
  filter_upwards [hp.eventually (Metric.ball_mem_nhds x (half_pos hr)),
    (tendsto_natCast_atTop_atTop.mono_left hu).eventually_ge_atTop (r+‖x‖)] with i hi hi' y hy
  have he : dist (p i) x < r/2 := hi
  have hy' := (dist_triangle y (p i) x).trans_lt (by linarith only [he,hy] :
    dist y (p i) + dist (p i) x < r)
  have hh (z) (hz : dist z x < r) : window f i z = f z := by
    have ht : ‖z‖ ≤ (i:ℝ)+1 :=
      (norm_le_norm_sub_add z x).trans (by rw [← dist_eq_norm]; linarith only [hz,hi'])
    rw [window,cut_one (by positivity) ht,mul_one]
  have hh' := he.trans (half_lt_self hr)
  rw [hh y hy',hh _ hh',rpow_one,← Real.dist_eq]
  exact hk.dist_le_mul _ (h hy') _ (h hh')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
