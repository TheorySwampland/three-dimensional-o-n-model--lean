module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving

/-! The magnetic probe unit, heat unit and temperature unit on the
same moving sequence. First remove the possible two-point contact,
then deduce scale invariance of the whole law from its separated words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Equator.Orbit
open Crossing (Spectrum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {Δ e a : ℝ} {μ : Spectrum} {u v : ℕ → ℕ}
    {hup : ∀ i, 0 < u i}

theorem Radial.homogeneous (d : Radial Q Δ μ) (n : ℕ) (l : Fin n → Fin 2)
    (x : Config 2 n) (hx : Function.Injective x) (r : Spacing) :
    Equator.Magnetic.kernel Q n l (r.val • x) =
      r.val ^ (-(n : ℝ) * Δ) * Equator.Magnetic.kernel Q n l x := by
  have hi : Function.Injective (r.val • x) := fun _ _ he =>
    hx (smul_right_injective _ r.property.ne' he)
  have ht := (d.conformal n l x hx).1 1 0 r.val (by simp) r.property
  simp only [Matrix.one_mulVec, add_zero] at ht
  rw [d.probe_kernel l hi,d.probe_kernel l hx,← mul_div_assoc]
  exact congrArg (fun y => y / d.unit.val ^ n) ht

theorem Recovers.scales (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hd : Detected Q Δ e) : Scales Q Δ := by
  obtain ⟨_,_,⟨d⟩,_⟩ := hd
  exact Equator.Law.scales_of_kernel hν hS hf hQ d.homogeneous
    fun g _ => h.variance hν hf hQ g

theorem Recovers.fixed (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (t : ℝ) : timeAct f t Q = Q := by
  obtain ⟨Δ,e,hd⟩ := h.detected hν hf hQ
  exact (fixed_iff_scales hν hS hf hQ).mpr ⟨Δ,h.scales hν hf hQ hd⟩ t

/-- All multiplier limits are taken on the initial realizing sequence.
In particular the mesh change retains every mixed magnetic moment. -/
theorem Recovers.moving_units (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : StrictMono u)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    (hd : Detected Q Δ e) (ha : 0 < a) (hvp : ∀ i, 0 < v i)
    (hv : Tendsto (fun i => (v i : ℝ) / u i) atTop (𝓝 a)) :
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f)
      (reciprocal (v i) (hvp i))) Q ∧
    Tendsto (fun i => b ν S f (v i) / b ν S f (u i)) atTop (𝓝 (a ^ (-Δ))) ∧
    Tendsto (fun i => Unit.p ν (v i) / Unit.p ν (u i)) atTop (𝓝 (a ^ (-e))) ∧
    Tendsto (fun i => Unit.T ν (v i) / Unit.T ν (u i)) atTop (𝓝 (a ^ (3-e))) := by
  have hz := vanishing_reciprocal hu hup
  have hQ : Q ∈ clusterLaws ν S f := ⟨_,hz,hc.1⟩
  have hs := h.scales hν hf hQ hd
  let r : Spacing := ⟨a⁻¹,inv_pos.mpr ha⟩
  let s (i : ℕ) : Spacing := ⟨((v i : ℝ) / u i)⁻¹,
    inv_pos.mpr (div_pos (Nat.cast_pos.mpr (hvp i)) (Nat.cast_pos.mpr (hup i)))⟩
  have ht : Tendsto s atTop (𝓝 r) := tendsto_subtype_rng.mpr (hv.inv₀ ha.ne')
  have he (i : ℕ) : Dilation.mesh (s i) (reciprocal (u i) (hup i)) =
      reciprocal (v i) (hvp i) := by
    apply Subtype.ext
    simp only [Dilation.mesh,s,reciprocal,inv_div]
    have hp : 0 < (u i : ℝ) := Nat.cast_pos.mpr (hup i)
    field_simp
  have hm := moving_limit hν hS hf hz hc.1 ht
  have hb := (moving_mesh hν hS hf hz hc.1 ht).2
  rw [act_eq_of_scales hν hS hf hQ hs] at hm
  rw [gain_eq_rpow hν hS hf hQ hs,show r.val = a⁻¹ from rfl,Real.inv_rpow ha.le,
    ← Real.rpow_neg ha.le] at hb
  simp only [he] at hm hb
  have hd' := h.scale hν hf hu hc hd
  refine ⟨hm, hb.congr' ?_, hd'.moving hν hu.tendsto_atTop ha hv,
    hd'.moving_T hν hu.tendsto_atTop ha hv⟩
  have hvt : Tendsto v atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hv.pos_mul_atTop ha (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop)).congr
      fun i => ?_
    exact div_mul_cancel₀ _ (Nat.cast_pos.mpr (hup i)).ne'
  filter_upwards [hvt.eventually (b_eq hν hS hf),
    hu.tendsto_atTop.eventually (b_eq hν hS hf)] with i hi hj
  rw [hi (hvp i), hj (hup i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
