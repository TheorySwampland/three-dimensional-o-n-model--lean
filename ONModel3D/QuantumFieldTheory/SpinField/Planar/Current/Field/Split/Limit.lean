module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split.Periodic

/-! Restrict the marked torus inequality to a fixed finite subset of
the lattice and take volume to infinity at fixed positive field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level)
open FixedCenter.Large.Temperature (two)
open scoped Topology

variable {h : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem magnet_limit (hh : 0 < h) :
    Tendsto (fun L : Side => level (N := 2) betaChi (project L) 0 h) atTop (𝓝 (magnet h)) :=
  Kernel.tendsto_magnetization (by decide) betaChi_pos hh 0

theorem triple_mono (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (x y : Site) :
    Bridge.fourPoint ν x y 0 0 ≤ Bridge.fourPoint (state h) x y 0 0 := by
  have hb := state_of_free hν
  have he := stationary_eq_isotropic_of_zero betaChi_pos hb.zero hb.stationary hb.gibbs
  have ht := ((Bridge.continuous_fourPoint x y 0 0).tendsto _).comp
    (Kernel.removal (by decide) betaChi_pos hb.zero (ExternalField.unit 0))
  rw [he]
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)]
    with k hk hkh
  have hk' : 0 < k := hk
  refine le_of_tendsto_of_tendsto' (triple_limit hk' x y) (triple_limit hh x y) fun L => ?_
  unfold triple Average.Rotor.read
  rw [XY.fourier_eq,XY.fourier_eq]
  refine XY.comparison _ (rotor L hk'.le).rate_nonneg ?_ _ _ _
  intro e
  cases e
  · exact le_rfl
  · exact (show k < h from hkh).le

theorem triple_mark (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (x y : Site) :
    magnet h * Bridge.fourPoint ν x y 0 0 ≤
      leg h x * twoPoint (state h) y + leg h y * twoPoint (state h) x := by
  refine (mul_le_mul_of_nonneg_left (triple_mono hν hh x y) (magnet_pos hh).le).trans ?_
  refine le_of_tendsto_of_tendsto' ((magnet_limit hh).mul (triple_limit hh x y))
    (((mark_limit hh x).mul (pair_limit hh y)).add ((mark_limit hh y).mul (pair_limit hh x)))
    fun L => ?_
  have ht := first (rotor L hh.le) 0 (project L x) (project L y)
  rw [Average.Rotor.moment_one,rotor_spin,
    show Average.Rotor.X (0 : Cube L) = fun σ => (σ 0).val 0 from rfl,
    FixedCenter.Large.Response.mean_level] at ht
  exact ht

/-- Unnormalized first and ordered second moment on the same window.
The middle entry is the two-term Wick estimate for the true spin pair. -/
theorem window (hh : 0 < h) (s : Finset Site) :
    (∑ x ∈ s, same h x * leg h x) ^ 2 ≤
      4 * harmonic h * ∑ x ∈ s, ∑ y ∈ s, same h x *
        (magnet h * (twoPoint (state h) (y-x) + twoPoint (state h) x)) * leg h y := by
  have hleft := (tendsto_finsetSum s fun x _ =>
    (same_limit hh x).mul (mark_limit hh x)).pow 2
  have hright := ((harmonic_limit hh).const_mul 4).mul
    (tendsto_finsetSum s fun x _ => tendsto_finsetSum s fun y _ =>
      ((same_limit hh x).mul ((magnet_limit hh).mul
        ((two_limit hh (y-x)).add (two_limit hh x)))).mul (mark_limit hh y))
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [(magnet_limit hh).eventually (lt_mem_nhds (magnet_pos hh)),
    Kernel.eventually_injOn s] with L hL hi
  have ht := periodic_second hh.le hL (s.image (project L))
  simp only [Finset.sum_image hi,map_sub] at ht ⊢
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
