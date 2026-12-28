module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Hankel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Damping

/-! The finite spectral measures at strictly positive delays. We
use the common power estimate only to bound each delayed profile.
Neither a fixed temperature nor a reciprocal sequence is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (laplace damping damping_finite damping_ae laplace_damping finite_laplace_ext)
open scoped Topology NNReal

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ} {σ τ : Measure ℝ}

structure Delay (P : FieldLaw 2) (r : ℝ) (σ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure σ
  energy : ∀ᵐ x ∂σ, 0 ≤ x
  reads : ∀ u : ℝ, 0 ≤ u → laplace σ u = profile P (r+u)

theorem continuous (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hP : P ∈ family S) : ContinuousOn (profile P) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_seqContinuous]
  intro x y hx
  exact hg.moving_profile hη hc hS (Y := fun _ => P) (fun _ => hP) tendsto_const_nhds
    y.property (fun i => (x i).property) (tendsto_subtype_rng.mp hx)

theorem delayed (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hP : P ∈ family S) (hr : 0 < r) : ∃ σ, Delay P r σ := by
  have ht : ContinuousOn (fun t => profile P (r+t)) (Ici 0) :=
    (continuous hS hg hη hc hP).comp (continuousOn_const.add continuousOn_id)
      fun _ h => add_pos_of_pos_of_nonneg hr h
  obtain ⟨b,a,z,h⟩ := hP
  have hs := h.strict hS hg hη hc hC
  obtain ⟨d,_,hd,_,hm⟩ := hs.growth
  have hb (k i : ℕ) : |profile P (r+i/(k:ℝ))| ≤ profile P r / d := by
    have hx : r ≤ r+i/(k:ℝ) := le_add_of_nonneg_right (by positivity)
    have hy := hs.positive _ (hr.trans_le hx)
    rw [abs_of_pos hy,le_div_iff₀' hd]
    have hv : 1 ≤ ((r+i/(k:ℝ))/r) ^ (1+η) :=
      Real.one_le_rpow ((one_le_div hr).mpr hx) (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd.le hv) hy.le).trans
      (hm _ _ hr hx).1
  obtain ⟨ρ,_,hρ,_⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments ht fun k _ =>
    (hankel h hS hg hη hc hr k).exists_hausdorff_measure ⟨_,hb k⟩
  have hv : Measurable (fun x : ℝ≥0 => (x:ℝ)) := by fun_prop
  refine ⟨ρ.toMeasure.map (fun x : ℝ≥0 => (x:ℝ)),inferInstance,?_,?_⟩
  · exact (ae_map_iff hv.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun x => x.property)
  intro t ht
  rw [laplace,integral_map (f := fun x => Real.exp (-(t*x))) hv.aemeasurable (by fun_prop)]
  simpa only [neg_mul] using hρ t ht

theorem Delay.later (h : Delay P r σ) {t : ℝ} (ht : 0 ≤ t) :
    Delay P (r+t) (damping σ t) := by
  have := h.finite
  refine ⟨damping_finite.mpr ?_,damping_ae.mpr h.energy,?_⟩
  · refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    filter_upwards [h.energy] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx))
  intro s hs
  rw [laplace_damping,h.reads _ (add_nonneg ht hs),add_assoc]

theorem Delay.unique (h : Delay P r σ) (k : Delay P r τ) : σ = τ := by
  have := h.finite
  have := k.finite
  exact finite_laplace_ext h.energy k.energy fun n =>
    (h.reads _ (Nat.cast_nonneg n)).trans (k.reads _ (Nat.cast_nonneg n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
