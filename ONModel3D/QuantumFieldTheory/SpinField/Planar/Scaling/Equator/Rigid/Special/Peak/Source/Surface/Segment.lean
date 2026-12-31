module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single global density envelope provides an admissible
line for every sufficiently small length perturbation. Only a
local derivative bound for the moving direction is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Optics (intensity window Whole)
open Expansion (affine Along)
open Critical
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : Ultrafilter ℕ} {s : ℕ → X} {x : X} {D : X → Point 2 → ℝ}
    {d R : ℝ} {p L : Point 2 → ℝ} {F : ℕ → Frame} {z : ℕ → Site} {y : Point 2}

theorem along (hu : (u : Filter ℕ) ≤ atTop)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y))
    (hs : Tendsto s u (𝓝 x)) (hp : Whole p) (hi : ContDiff ℝ 1 p)
    (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ᶠ i in u, ∀ t : ℝ, |t| ≤ 1 → ∀ q, affine p (D (s i)) t q ∈ Icc 0 (2*p q)) :
    ∃ B, Along u F z B (window p) (follow D s) p (D x) := by
  obtain ⟨M,hM,hm⟩ := hp
  have ho : Tendsto (0 : ℕ → Point 2) u (𝓝 0) := tendsto_const_nhds
  refine ⟨2*M,?_,Optics.window_tracks hu hi.continuous,tracks hu hd.continuous hs,
    Optics.window_varies hu hi ho,varies hu hd hs ho,
    Optics.window_varies hu hi hz,varies hu hd hs hz⟩
  filter_upwards [he] with i hi' t ht
  rw [follow,← window_affine]
  have hc : Continuous (D (s i)) := hd.continuous.comp (continuous_const.prodMk continuous_id)
  refine applied (by positivity) (hi.continuous.add (hc.const_smul t)).measurable (fun q => ?_) i
  have hh := hi' t ht q
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hm.bound q)) (by norm_num)

def bend (d : ℝ) (L : Point 2 → ℝ) (D : X → Point 2 → ℝ) (r : ℝ × X) :=
  delta d L (D r.2) r.1

theorem bend_smooth (d : ℝ) (hl : ContDiff ℝ 1 L) (hd : ContDiff ℝ 1 (Function.uncurry D)) :
    ContDiff ℝ 1 (Function.uncurry (bend d L D)) := by
  have he : ContDiff ℝ 1 (fun r : (ℝ × X) × Point 2 => D r.1.2 r.2) :=
    hd.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact (contDiff_const.mul (hl.comp contDiff_snd)).exp.mul
    ((ratio_smooth d).comp ((contDiff_fst.comp contDiff_fst).prodMk he))

theorem path (hu : (u : Filter ℕ) ≤ atTop)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y))
    (hs : Tendsto s u (𝓝 x)) {t : ℕ → ℝ} (ht : Tendsto t u (𝓝 0))
    (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L)
    (hd : ContDiff ℝ 1 (Function.uncurry D)) (hb : ∀ᶠ i in u, ∀ q, |D (s i) q| ≤ R) :
    ∃ κ > (0:ℝ), ∃ B, Along u F z B (window (intensity d L))
      ((2*κ) • (fun i => window (delta d L (D (s i)) (t i)) i))
      (intensity d L) ((2*κ) • delta d L (D x) 0) := by
  obtain ⟨κ,hκ,he⟩ := ratio_bound d R
  let P (r : ℝ × X) := (2*κ) • bend d L D r
  have hP : ContDiff ℝ 1 (Function.uncurry P) := (bend_smooth d hl hd).const_smul (2*κ)
  have hi : ContDiff ℝ 1 (intensity d L) := (contDiff_const.mul hl).exp
  have hv : follow P (fun i => (t i,s i)) =
      (2*κ) • (fun i => window (delta d L (D (s i)) (t i)) i) := by
    funext i q
    simp only [follow,P,bend,window,Pi.smul_apply,smul_eq_mul,mul_assoc]
  refine ⟨κ,hκ,?_⟩
  rw [← hv]
  refine along hu hz (ht.prodMk_nhds hs) hp hi hP ?_
  filter_upwards [hb,ht.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1)] with i hi' ht' a ha q
  exact segment_mem (he ht' (hi' q)) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
