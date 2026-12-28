module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Level
import Mathlib.Tactic.Linarith

/-! Recover an uncut table from convergence at every complexity and
a uniform bound on the exterior. No separate bound on the exterior of
the limiting table is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Meet.Weight Real
open scoped Topology

variable {ι Ω V R : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup R] [NormedSpace ℝ R] {S : Space Ω V R}
  {l : Filter ι} {x : ι → V} {z : V}

theorem tail (h : Decay l S x) :
    Tendsto (fun p : ℕ × ι => S.mask p.1 (x p.2) - x p.2) (atTop ×ˢ l) (𝓝 0) := by
  obtain ⟨d, hd, C, hC, he⟩ := h
  have ht : Tendsto (fun n : ℕ => exp (-d * n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  have hu := ht.const_mul C
  rw [mul_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hu.comp tendsto_fst)
  filter_upwards [tendsto_snd.eventually he] with p hp
  exact Space.exterior hd.le hC hp _

theorem uncut [l.NeBot]
    (ht : Tendsto (fun p : ℕ × ι => S.mask p.1 (x p.2) - x p.2) (atTop ×ˢ l) (𝓝 0))
    (hc : ∀ A : ℕ, Tendsto (fun s => S.mask A (x s)) l (𝓝 (S.mask A z))) :
    Tendsto x l (𝓝 z) := by
  have hx (i : Ω) : Tendsto (fun s => S.read i (x s)) l (𝓝 (S.read i z)) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (S.size i)
    simpa only [Function.comp_def, S.project, ite_eq_left hn.le] using
      ((S.read i).continuous.tendsto _).comp (hc n)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : (0:ℝ) < ε/4 := by linarith
  obtain ⟨s, hs, t, ht', he⟩ := eventually_prod_iff.mp
    (ht.norm.eventually_le_const (by simpa only [norm_zero] using hε'))
  obtain ⟨A, hA⟩ := hs.exists
  have hz : ‖S.mask A z - z‖ ≤ ε/4 := by
    refine S.norming _ _ hε'.le fun i => ?_
    have hlim := (((S.read i).continuous.tendsto _).comp (hc A)).sub (hx i)
    rw [map_sub]
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [ht'] with j hj
    change ‖S.read i (S.mask A (x j)) - S.read i (x j)‖ ≤ ε/4
    rw [← map_sub]
    exact ((S.read i).le_of_opNorm_le (S.contract i) _).trans
      (by rw [one_mul]; exact he hA hj)
  filter_upwards [ht', Metric.tendsto_nhds.mp (hc A) _ hε'] with j hj h₁
  have h₂ : dist (S.mask A (x j)) (x j) ≤ ε/4 := by
    rw [dist_eq_norm]
    exact he hA hj
  rw [← dist_eq_norm] at hz
  linarith only [h₁, h₂, hz, hε, dist_triangle_left (x j) z (S.mask A (x j)),
    dist_triangle (S.mask A (x j)) (S.mask A z) z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
