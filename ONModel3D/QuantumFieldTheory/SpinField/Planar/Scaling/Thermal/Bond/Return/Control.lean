module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform neighborhoods of separated endpoints on the realizing
sequence. The radial price controls the shell and the row estimates
with the same fixed choice of lattice multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Collision Filter MeasureTheory QFTInfra.Foundation NonGaussian
open Collision.Ring (factor factor_antitone link row_bound_at)
open Harmonic.Magnetic (mesh vanishing)
open Harmonic.Spatial (point unit_zero)
open Crossing (Spectrum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ r ε : ℝ} {μ : Spectrum} {u : ℕ → ℕ} {hS : IsRawField S}

theorem Radial.charge_near (d : Radial Q Δ μ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q))
    {x y : Point 2} (hxy : x ≠ y) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in (price Δ hu).net, ∀ i j : Site,
      dist (point n i) x ≤ δ → dist (point n j) y ≤ δ →
      |link ν (adjust d.chargeUnit (probeUnit ν S f)) n i j - powerKernel Δ x y| < ε := by
  have hpos : 0 < 2 * d.chargeUnit.val ^ 2 := mul_pos two_pos (sq_pos_of_pos d.chargeUnit.property)
  have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  obtain ⟨δ,hδ,hb⟩ := Equator.Magnetic.probe_uniform hν hS hf ![0,0] hi
    (div_pos (half_pos he) hpos)
  have ha := Ratio.tendsto_atBot_of_vanishing (vanishing hu)
  have ht := d.charge_grid hν hS hf (vanishing hu) hl hxy
  refine ⟨δ,hδ,eventually_map.mpr ?_⟩
  filter_upwards [ha.eventually hb,(unit_zero hu).eventually_le_const hδ,
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with k hk hu' hn i j hi hj
  let a := mesh (u k)
  have hh := hk ![i,j] ![Collision.cell a x,Collision.cell a y]
    (by intro t; fin_cases t; exact hi; exact hj)
    (by intro t; fin_cases t; exact (rounded_dist _ _).trans hu';
        exact (rounded_dist _ _).trans hu')
  simp only [Equator.Magnetic.pair_formula hν,Matrix.cons_val_zero,Matrix.cons_val_one,
    ite_true] at hh
  have hw := (le_div_iff₀' hpos).mp hh
  rw [← abs_of_pos hpos,← abs_mul] at hw
  have hd : |link ν (adjust d.chargeUnit (probeUnit ν S f)) (u k) i j -
      grid ν (adjust d.chargeUnit (probeUnit ν S f)) a x y| ≤ ε/2 := by
    convert hw using 2
    simp only [link,Ring.spinUnit,grid,adjust,a,Function.comp_apply]
    ring
  rw [Real.dist_eq] at hn
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt hd hn).trans_eq (add_halves ε))

private theorem quarter (hu : Δ ≤ 3/4) (hr : 0 < r) :
    factor Δ (r/4) ≤ 16 * factor Δ r := by
  have ht : (4:ℝ) ^ (2 * Δ) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show 2 * Δ ≤ 2 by linarith only [hu])).trans_eq (by norm_num)
  rw [factor,Real.div_rpow hr.le (by norm_num),neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
    div_inv_eq_mul,factor,neg_mul,mul_comm (r ^ _)]
  exact mul_le_mul_of_nonneg_right ht (Real.rpow_pos_of_pos hr _).le

theorem Recovers.charge_control (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (d : Radial Q Δ μ) (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (mesh (u i))) atTop (𝓝 Q)) :
    Ring.Control ν (adjust d.chargeUnit (probeUnit ν S f)) (price Δ hu) := by
  have hd : 0 < Δ := by linarith only [d.lower]
  refine ⟨hν,fun {_ _} => factor_antitone hd,fun {_ _} => factor_antitone hd,
    fun _ => le_rfl,fun {_} => quarter d.upper,?_,?_,?_,fun {_} => d.charge_edge hν hS hf hu hl,
    fun {_ _} hx {_} => d.charge_near hν hS hf hu hl hx,
    row_bound_at hν (h.charge_box hν hf d hu hl) (fun {_ _} => factor_antitone hd)⟩
  · exact tendsto_rpow_neg_nhdsGT_zero (by linarith only [hd] : -2*Δ < 0)
  · intro t ht
    refine ⟨t,ht,le_rfl,?_⟩
    intro s hs hst
    exact (factor_antitone hd (by positivity : 0 < s/4)
      (by linarith only [hst] : s/4 ≤ t)).trans (quarter d.upper hs)
  intro t ht
  exact Real.continuousAt_rpow_const t _ (Or.inl ht.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
