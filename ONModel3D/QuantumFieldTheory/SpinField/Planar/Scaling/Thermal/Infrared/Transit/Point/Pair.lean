module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.PairProduct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lattice

/-! A single two-point moving limit controls both a uniformly
separated physical neighborhood and the radial observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision.Ring (spinUnit link factor reach)
open Harmonic.Spatial (index point unit unit_pos)
open Length.Return (Path Active Control)
open Reheat (Realization)
open Bond (price)
open scoped Topology

open Stress (position)
open NonGaussian.Threshold (axial)

structure Reading (ν : Path) (z : UnitFn) (Δ : ℝ) (u : ℕ → ℕ) : Prop where
  free : ∀ n, Active (ν n)
  late : Tendsto u atTop atTop
  pair : ∀ {v : ℕ → ℕ}, Tendsto v atTop (map u atTop) →
    ∀ {x y : Point 2}, x ≠ y →
    ∀ {i j : ℕ → Site}, Tendsto (fun k => point (v k) (i k)) atTop (𝓝 x) →
    Tendsto (fun k => point (v k) (j k)) atTop (𝓝 y) →
    Tendsto (fun k => link (ν (v k)) z (v k) (i k) (j k)) atTop (𝓝 (powerKernel Δ x y))

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {u : ℕ → ℕ} {Δ : ℝ} {R : Spacing}

theorem Grid.reading (h : Realization S b a z Q) (hS : IsRawField S)
    (hs : Scales Q Δ) (hc : Conformal (Reheat.componentKernel Q) Δ) (hu : StrictMono u)
    (ht : Tendsto (fun i => (a i).val / unit (u i)) atTop (𝓝 R.val)) :
    Reading (state u b) (physical u z (amplitude R Δ)) Δ u := by
  refine ⟨fun n => Active.band _,hu.tendsto_atTop,?_⟩
  intro v hv x y hxy i j hi hj
  let X : Config 2 2 := ![x,y]
  let Y : ℕ → Fin 2 → Site := fun k => ![i k,j k]
  have hx : Function.Injective X := Matrix.injective_pair_iff_ne.mpr hxy
  have hy : Tendsto (fun k => point (v k) ∘ Y k) atTop (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    fin_cases k
    · exact hi
    exact hj
  obtain ⟨_,_,_,_,_,_,hd⟩ := h.canonical hS hs
  have hw := (spin h hS hc hu ht hv ![0,0] hx hy).const_mul 2
  have he : Reheat.componentKernel Q 2 ![0,0] X = powerKernel Δ x y :=
    (hd 0 0 x y hxy).trans (ite_eq_left rfl)
  erw [he,inv_pow,Real.sq_sqrt zero_le_two,← mul_assoc,mul_inv_cancel₀ two_ne_zero,one_mul] at hw
  refine hw.congr fun k => ?_
  have hf := Length.input (b (Function.invFun u (v k)))
  have hl := Active.band (b (Function.invFun u (v k)))
  rw [Ring.link,state, ← hl.twoPoint_neg (i k - j k),neg_sub]
  simp only [spinMoment, Fin.prod_univ_two, Y, Matrix.cons_val_zero, Matrix.cons_val_one]
  erw [hf.symmetric.coordinate_pair hf.reflected.stationary 0 (i k) (j k)]
  norm_num only [show ((2:ℕ+):ℝ) = 2 by norm_num]
  ring_nf
  rfl

namespace Reading

variable {μ : Path} {w : UnitFn} {x y : Point 2} {r ε : ℝ}

theorem near (h : Reading μ w Δ u) (hxy : x ≠ y) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in map u atTop, ∀ i j : Site,
      dist (point n i) x ≤ δ → dist (point n j) y ≤ δ →
      |link (μ n) w n i j - powerKernel Δ x y| < ε := by
  by_contra! hb
  let d (k : ℕ) := 1/(k+1 : ℝ)
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm (k : ℕ) : ∃ t ≥ k, ∃ i j : Site, dist (point (u t) i) x ≤ d k ∧
      dist (point (u t) j) y ≤ d k ∧ ε ≤ |link (μ (u t)) w (u t) i j - powerKernel Δ x y| := by
    have hh := hb (d k) (by unfold d; positivity)
    rw [frequently_map] at hh
    obtain ⟨t,h,hk⟩ := (hh.and_eventually (eventually_ge_atTop k)).exists
    exact ⟨t,hk,h⟩
  choose t hk i j hi hj he using hm
  have hlt : Tendsto t atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hd := h.pair (v := u ∘ t) (tendsto_map.comp hlt) hxy (i := i) (j := j)
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hi ht))
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hj ht))
  obtain ⟨k,hk'⟩ := (Metric.tendsto_nhds.mp hd _ hε).exists
  rw [Real.dist_eq] at hk'
  exact (he k).not_gt hk'

theorem axis (h : Reading μ w Δ u) (hr : 0 < r) :
    Tendsto (fun n => spinUnit w n ^ 2 * axial (μ n) (reach n r))
      (map u atTop) (𝓝 (factor Δ r)) := by
  let x : Point 2 := Pi.single 0 r
  have hx : x ≠ 0 := by
    intro he
    exact hr.ne' (by simpa [x] using congrFun he 0)
  have hcell (n : ℕ) : index n x = Pi.single 0 (reach n r : ℤ) := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp only [Harmonic.Spatial.index,ConstructiveQFT.Model.Ising3D.ScalingLimit.translationSite,
        x,Pi.single_eq_same,reach]
      exact (Int.natCast_floor_eq_floor (div_nonneg hr.le (unit_pos n).le)).symm
    simp [Harmonic.Spatial.index,ConstructiveQFT.Model.Ising3D.ScalingLimit.translationSite,x,hj]
  have hz (n : ℕ) : index n 0 = 0 := by
    funext j
    simp [Harmonic.Spatial.index,ConstructiveQFT.Model.Ising3D.ScalingLimit.translationSite]
  have he : powerKernel Δ x 0 = factor Δ r := by
    simp [powerKernel,Critical.Interaction.radius,x,Pi.single_apply,Real.sqrt_sq hr.le,factor]
  rw [tendsto_map'_iff]
  simpa only [Function.comp_def,link,hcell,hz,sub_zero,he,twoPoint,Threshold.axial] using
    h.pair (v := u) le_rfl hx (i := fun k => index (u k) x) (j := fun k => index (u k) 0)
      ((Harmonic.Spatial.grid_limit h.late tendsto_const_nhds))
      ((Harmonic.Spatial.grid_limit h.late tendsto_const_nhds))

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
