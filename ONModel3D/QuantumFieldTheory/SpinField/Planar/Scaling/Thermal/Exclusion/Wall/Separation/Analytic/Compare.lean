module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Splice

/-! The same finite-displacement estimate controls motion of a
new stress in space. The rounded centers need only converge at each
fixed configuration, with no uniform rate of convergence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {r : ℝ}
    {a b : ι → Site} {x y : Point 2}

theorem near_box (hn : Tendsto N l atTop)
    (ha : Tendsto (fun i => scale (N i) (a i)) l (𝓝 x))
    (hb : Tendsto (fun i => scale (N i) (b i)) l (𝓝 y))
    (hr : dist x y < r) :
    ∀ᶠ i in l, a i - b i ∈ box ⌊r*N i⌋₊ := by
  have hp := dist_nonneg.trans_lt hr
  have hu : Tendsto (fun i => (⌊r*N i⌋₊:ℝ)/N i) l (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hp.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [(ha.dist hb).eventually_lt hu hr,hn.eventually (eventually_gt_atTop 0)] with i hi hj
  rw [Critical.mem_box_norm]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro k
  have hN : 0 < (N i:ℝ) := Nat.cast_pos.mpr hj
  rw [dist_eq_norm] at hi
  have he := (norm_le_pi_norm (scale (N i) (a i) - scale (N i) (b i)) k).trans_lt hi
  rw [Pi.sub_apply,scale,scale,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hN,
    div_lt_div_iff_of_pos_right hN] at he
  rw [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub]
  exact he.le

variable {m : ℕ} {E : Type*} [MetricSpace E] {u : E} {p : E → Fin m → Point 2}
    {z : E → ι → Fin m → Site} {X : ι → Fin m → Probe} {W : ι → Probe} {G : E → ℝ}

theorem continuous_value [l.NeBot] (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hX : ∀ k, Walk.Priced l N (fun i => X i k))
    (hr : 0 < r) (hu : r ≤ 1) (hc : ∀ᶠ i in l, Walk.Clear (N i) r (W i) (z u i))
    (hp : ∀ k, ContinuousAt (fun v => p v k) u)
    (hz : ∀ᶠ v in 𝓝 u, ∀ k, Tendsto (fun i => scale (N i) (z v i k)) l (𝓝 (p v k)))
    (hg : ∀ᶠ v in 𝓝 u, Tendsto (fun i => value (W i) (z v i) (X i)) l (𝓝 (G v))) :
    ContinuousAt G u := by
  let s (v : E) := dist v u + ∑ k, dist (p v k) (p u k)
  have hs' : ContinuousAt s u :=
    (continuousAt_id.dist continuousAt_const).add
      (tendsto_finsetSum _ fun k _ => (hp k).tendsto.dist (tendsto_const_nhds (x := p u k)))
  have hs : Tendsto s (𝓝[≠] u) (𝓝 0) := by
    have he := hs'.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
    rwa [show s u = 0 by simp [s]] at he
  have ha : ∀ᶠ v in 𝓝[≠] u, 0 < s v := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact add_pos_of_pos_of_nonneg (dist_pos.mpr hv) (Finset.sum_nonneg fun _ _ => dist_nonneg)
  have he := Walk.change ht hn hw hr hu hX
    (x := fun b : E × ι => z u b.2) (y := fun b => z b.1 b.2)
    (eventually_curry_iff.mpr (.of_forall fun _ => hc)) hs ha
  have hh : ∀ᶠ b in (𝓝[≠] u).curry l, ∀ k, z b.1 b.2 k - z u b.2 k ∈ box ⌊s b.1*N b.2⌋₊ := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [self_mem_nhdsWithin,hz.filter_mono nhdsWithin_le_nhds] with v hv hv'
    refine eventually_all.mpr fun k => near_box hn (hv' k) (hz.self_of_nhds k) ?_
    exact lt_add_of_pos_of_le (dist_pos.mpr hv)
      (Finset.single_le_sum (f := fun k => dist (p v k) (p u k))
        (fun _ _ => dist_nonneg) (Finset.mem_univ k))
  refine continuousAt_iff_punctured_nhds.mpr (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  have ht' := eventually_curry_iff.mp ((he hh).abs.eventually_lt_const
    (by rw [abs_zero]; exact half_pos hε))
  filter_upwards [ht',hg.filter_mono nhdsWithin_le_nhds] with v hv hv'
  rw [Real.dist_eq]
  exact (le_of_tendsto (hv'.sub hg.self_of_nhds).abs (hv.mono fun _ h => h.le)).trans_lt
    (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
