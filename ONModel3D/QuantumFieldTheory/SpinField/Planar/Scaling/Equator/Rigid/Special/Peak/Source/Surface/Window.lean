module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cutoff can follow a varying smooth source on finite
dimensional parameter spaces. Its trace and its local modulus
are unchanged on each fixed chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem cut_smooth)
open Optics (window)
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : Ultrafilter ℕ} {s : ℕ → X} {x : X} {f : X → Point 2 → ℝ}

def follow (f : X → Point 2 → ℝ) (s : ℕ → X) (i : ℕ) := window (f (s i)) i

omit [NormedSpace ℝ X] in
theorem tracks (hu : (u : Filter ℕ) ≤ atTop)
    (hf : Continuous (Function.uncurry f)) (hs : Tendsto s u (𝓝 x)) :
    Cloud.tracks u (follow f s) (f x) := by
  intro y p hp
  refine ((hf.tendsto (x,y)).comp (hs.prodMk_nhds hp)).congr' ?_
  filter_upwards [hp.norm.eventually_le_const (lt_add_one _),
    (tendsto_natCast_atTop_atTop.mono_left hu).eventually_ge_atTop ‖y‖] with i hi hi'
  rw [follow,window,cut_one (by positivity) (hi.trans (add_le_add hi' le_rfl)),mul_one]
  rfl

theorem varies (hu : (u : Filter ℕ) ≤ atTop)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hs : Tendsto s u (𝓝 x))
    {y : Point 2} {p : ℕ → Point 2} (hp : Tendsto p u (𝓝 y)) :
    Cloud.Varies u (follow f s) p := by
  obtain ⟨K,U,hU,hk⟩ := (hf.contDiffAt (x := (x,y))).exists_lipschitzOnWith
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨1,one_pos,K,K.coe_nonneg,r/68,by positivity,?_⟩
  filter_upwards [hp.eventually (Metric.ball_mem_nhds y (half_pos hr)),
    hs.eventually (Metric.ball_mem_nhds x hr),
    (tendsto_natCast_atTop_atTop.mono_left hu).eventually_ge_atTop (r+‖y‖)] with i hi hx hi' z hz
  have he : dist (p i) y < r/2 := hi
  have hz' := (dist_triangle z (p i) y).trans_lt (by linarith only [he,hz] :
    dist z (p i) + dist (p i) y < r)
  have hh (w) (hw : dist w y < r) : follow f s i w = f (s i) w := by
    have ht : ‖w‖ ≤ (i:ℝ)+1 :=
      (norm_le_norm_sub_add w y).trans (by rw [← dist_eq_norm]; linarith only [hw,hi'])
    rw [follow,window,cut_one (by positivity) ht,mul_one]
  have hm (w) (hw : dist w y < r) : (s i,w) ∈ U := by
    apply h
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt hx hw
  have hh' := he.trans (half_lt_self hr)
  rw [hh z hz',hh _ hh',rpow_one,← Real.dist_eq]
  have ht := hk.dist_le_mul _ (hm _ hz') _ (hm _ hh')
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at ht
  exact ht

theorem applied {B : ℝ} (hB : 0 < B) {g : Point 2 → ℝ} (hg : Measurable g)
    (h : ∀ y, g y ∈ Icc 0 (B * Decay.density y)) (i : ℕ) :
    Decay.Applied B (window g i) := by
  have hb (x) : |window g i x| ≤ B * Decay.density x := by
    rw [window,abs_mul,abs_of_nonneg (cut_mem _ x).1,abs_of_nonneg (h x).1]
    exact (mul_le_of_le_one_right (h x).1 (cut_mem _ _).2).trans (h x).2
  have hm := hg.mul (cut_smooth (i+1)).continuous.measurable
  have hp : (1:ℝ) ∈ Ioc 0 1 := ⟨one_pos,le_rfl⟩
  have hf : Pairwise fun i j => 1 ≤ dist ((Fin.elim0 : Config 2 0) i) (Fin.elim0 j) :=
    fun i => Fin.elim0 i
  refine ⟨⟨⟨hp,hB,hf,fun j => Fin.elim0 j,hm,hb⟩,
    4*((i:ℝ)+1),hp,hB,hf,fun j => Fin.elim0 j,?_,hm,fun x =>
      (hb x).trans (mul_le_of_le_one_right hB.le (Decay.unit _))⟩,fun x =>
        mul_nonneg (h x).1 (cut_mem _ _).1⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun ht => hx (mul_eq_zero_of_right _ (cut_zero (by positivity) ht.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
