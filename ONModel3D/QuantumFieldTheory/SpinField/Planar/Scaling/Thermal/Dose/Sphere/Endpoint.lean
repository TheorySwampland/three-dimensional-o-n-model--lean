module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Passage
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Limit

/-! Endpoint control in the magnetic unit of the chosen realization.
At outer width 256^n times the inner width the probe law returns to
the very same cluster. The heat determinant therefore retains its
finite-graph constant, independently of the two endpoint words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Insertion.Radial (Word energy)
open Endpoint (raw centers steps steps_upper steps_limit steps_pos Represents Layout
  outerWidth grows mesh_limit outer pairing)
open NonGaussian.Threshold (boxDensity)
open Crossing (Spectrum)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {μ : Spectrum} {Δ e t : ℝ}
    {m : ℕ} {y : Config 2 m} {hS : IsRawField S} (d : Bond.Radial Q Δ μ)

private theorem arm_bound (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist)
    (hp : 0 < t) (hu : t ≤ 1) :
    ∃ L > (0:ℝ), ∀ᶠ p in atTop, (unit d ν S f (inverseWidth p)).val *
      arm betaChi (box (steps t p - 1)) 0 ≤ L := by
  obtain ⟨C,hC,hcost⟩ := WallGate.cost_inner ht
  have ha := Shell.Arm.bound hν hC (eventually_atTop.mpr ⟨2,hcost⟩)
  obtain ⟨A,hA,hd⟩ := Bond.density_probe hν hS hf
  obtain ⟨B,hb'⟩ := hb.control hν hf ht
  have hB := zero_lt_one.trans_le hb'.one
  let L := B * (2/t)^(11/4:ℝ) * A
  have hL : 0 < L := by unfold L; positivity
  have hw : 0 < d.unit.val := d.unit.property
  refine ⟨d.unit.val * (32*C) * Real.sqrt L,by positivity,?_⟩
  have hs := (tendsto_nat_floor_mul_atTop _ hp).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)
  filter_upwards [hs.eventually ha,steps_pos hp,
    (steps_limit hp).eventually_const_le (half_lt_self hp)] with p hx hr hs'
  have hr' : (0:ℝ) < steps t p := Nat.cast_pos.mpr hr
  have hp' : (0:ℝ) < p.val := Nat.cast_pos.mpr p.pos
  have he : (p.val:ℝ)⁻¹ * (steps t p:ℝ) ≤ 1 := (steps_upper hp p).trans hu
  rw [inv_mul_le_iff₀ hp',mul_one] at he
  have hm : steps t p ≤ p.val := Nat.cast_le.mp he
  change t/2 ≤ (p.val:ℝ)⁻¹ * (steps t p:ℝ) at hs'
  rw [le_inv_mul_iff₀ hp'] at hs'
  have hratio : (p.val:ℝ) / steps t p ≤ 2 / t := by
    rw [div_le_div_iff₀ hr' hp]
    linarith only [hs']
  let z := (probeUnit ν S f (inverseWidth p)).val
  have hz : 0 < z := (probeUnit ν S f _).property
  have hb₁ : boxDensity ν p.val ≤ A * (z⁻¹)^2 := by
    have hv := (hd p.val p.pos).1
    rw [Bond.b,dite_eq_left p.pos] at hv
    exact hv
  have hD : boxDensity ν (steps t p) ≤ L * (z⁻¹)^2 := by
    have hv := hb'.field _ _ hr hm
    rw [Transport.mark_rpow hr hm] at hv
    refine hv.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio
        (by norm_num : (0:ℝ) ≤ 11/4)) hB.le) hb₁
        (Threshold.boxDensity_pos hν p.pos).le (by positivity)).trans_eq ?_)
    rw [← mul_assoc]
  change d.unit.val * z * arm betaChi (box (steps t p - 1)) 0 ≤ _
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ d.unit.val * z)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (by positivity : 0 ≤ 32*C))
    (by positivity : 0 ≤ d.unit.val * z)).trans_eq ?_
  rw [Real.sqrt_mul hL.le,Real.sqrt_sq (inv_pos.mpr hz).le]
  field_simp

private theorem represent (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist)
    (l : Fin m → Fin 2) (hy : Function.Injective y)
    {U : Set (Point 2)} (ho : IsOpen U) (hu : ∀ i, y i ∈ U)
    (T : ℕ+ → Set Site) (hT : ∀ p, position (inverseWidth p) ⁻¹' U ⊆ T p) :
    ∃ A > (0:ℝ), ∀ᶠ p in atTop, ∃ F, Represents ν (T p) F (raw (unit d ν S f) p l y) A := by
  obtain ⟨t,hp,hle,hgeo⟩ := Endpoint.exists_layout hy ho hu
  obtain ⟨L,hL,hl⟩ := arm_bound d hν hf hb ht hp hle
  refine ⟨L ^ m,pow_pos hL _,?_⟩
  filter_upwards [hgeo,hl] with p hg hstep
  have hg' : Layout (centers p y) (steps t p) (T p) :=
    ⟨hg.pos,hg.separate,fun i => (hg.support i).trans (hT p)⟩
  exact hg'.representative hν l hstep

theorem inside (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (y : Word) :
    ∃ A > (0:ℝ), ∀ᶠ p in atTop, ∃ F,
      Represents ν (box (2*p.val) : Set Site) F (Endpoint.inner (unit d ν S f) p y) A := by
  refine represent d hν hf hb ht y.label y.distinct
    (U := {u | ‖u‖ < 2}) (isOpen_lt continuous_norm continuous_const) ?_ _ ?_
  · intro i
    exact ((Collision.norm_le_radius _).trans_lt (y.inside i)).trans one_lt_two
  intro p u hu
  have he : ‖position (inverseWidth p) u‖ = (p.val : ℝ)⁻¹ * ‖u‖ :=
    norm_sample_site _ _
  change ‖position (inverseWidth p) u‖ < 2 at hu
  rw [he,inv_mul_lt_iff₀ (Nat.cast_pos.mpr p.pos)] at hu
  apply mem_box_norm.mpr
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (p.val : ℝ)] using hu.le

theorem outside (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hb : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) (x : Word) :
    ∃ A > (0:ℝ), ∀ᶠ p in atTop, ∃ F,
      Represents ν (box (96*p.val) : Set Site)ᶜ F (outer (unit d ν S f) p x) A := by
  refine represent d hν hf hb ht x.label (Endpoint.outer_injective x)
    (U := {u | 96 < ‖u‖}) (isOpen_lt continuous_const continuous_norm) ?_ _ ?_
  · intro i
    change 96 < ‖(256:ℝ) • x.outer i‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 256)]
    linarith only [(x.outside i).trans_le (Collision.Ring.radius_le_two_norm _)]
  intro p u hu hm
  have he : ‖position (inverseWidth p) u‖ = (p.val : ℝ)⁻¹ * ‖u‖ :=
    norm_sample_site _ _
  change 96 < ‖position (inverseWidth p) u‖ at hu
  rw [he,lt_inv_mul_iff₀ (Nat.cast_pos.mpr p.pos)] at hu
  apply hu.not_ge
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (p.val : ℝ)] using mem_box_norm.mp hm

def width (h : Realizes ν S f u Q) (i : ℕ) : ℕ+ := ⟨u i,h.pos i⟩

theorem grows_width (h : Realizes ν S f u Q) : Tendsto (width h) atTop atTop :=
  tendsto_atTop.mpr fun n => h.strict.tendsto_atTop.eventually (eventually_ge_atTop n.val)

include d in
private theorem detected (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hb : Bond.Recovers ν hS f) (h : Realizes ν S f u Q) :
    ∃ e, Bond.Detected Q Δ e := by
  obtain ⟨_,e,L,μ',⟨d'⟩,hl,hd,hv⟩ := hb.detected hν hf h.cluster
  rw [d.dimension_unique d']
  exact ⟨e,L,μ',⟨d'⟩,hl,hd,hv⟩

theorem pairing_limit (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hb : Bond.Recovers ν hS f) (h : Realizes ν S f u Q)
    (n : ℕ) (x y : Word) :
    Tendsto (fun i => ∫ σ, Endpoint.inner (unit d ν S f) (width h i) y σ *
      outer (unit d ν S f) (outerWidth (width h i) n) x σ ∂ν.toMeasure)
      atTop (𝓝 (pairing d.K Δ n x y)) := by
  let v := fun i => (outerWidth (width h i) n).val
  have hv : Tendsto (fun i => (v i : ℝ) / u i) atTop (𝓝 ((256:ℝ)^n)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    change _ = ((256 ^ n * u i : ℕ) : ℝ) / u i
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (h.pos i)).ne']
  have hp (i) : 0 < v i := (outerWidth (width h i) n).pos
  obtain ⟨_,hd⟩ := detected d hν hf hb h
  obtain ⟨hc,hr,_⟩ := hb.moving_units hν hf h.strict h.limit hd (by positivity) hp hv
  have hpow : Tendsto (fun i => ((unit d ν S f (inverseWidth (width h i))).val /
      (unit d ν S f (inverseWidth (outerWidth (width h i) n))).val)^y.length) atTop
      (𝓝 (energy Δ y.length ((1/256:ℝ)^n))) := by
    rw [energy,one_div,inv_pow,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
    refine (hr.pow _).congr fun i => ?_
    simp only [Bond.b,dite_eq_left (hp i),dite_eq_left (h.pos i),unit,
      mul_div_mul_left _ _ d.unit.property.ne',inv_div_inv]
    rfl
  have ht : 0 < (1/256:ℝ)^n := by positivity
  have hu : (1/256:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw := grows_width h
  have hm := point d hν hS hf (a := fun i => inverseWidth (outerWidth (width h i) n))
    (mesh_limit.comp ((grows n).comp hw)) hc.1 (Fin.append x.label y.label)
    (Endpoint.joint_distinct x y ht hu)
    (x := fun i => Fin.append (centers (outerWidth (width h i) n) ((256:ℝ) • x.outer))
      (centers (width h i) y.point)) ((Endpoint.joint_positions n x y).comp hw)
  exact (hpow.mul hm).congr fun i => Endpoint.raw_pair ν _ x y _ _

theorem determinant (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hb : Bond.Recovers ν hS f) (h : Realizes ν S f u Q)
    (ht : Current.BoundedTwist) {C : ℝ} (hc : 0 < C) (he : Wall.ContinuousEstimate C)
    (k : ℕ) (x y : Fin k → Word) :
    ∃ D > (0:ℝ), ∀ n : ℕ, |(Matrix.of fun i j => pairing d.K Δ n (x i) (y j)).det| ≤
      D * (C^k / Real.sqrt (k.factorial : ℝ))^n := by
  choose A hA hu using fun i => inside d hν hf hb ht (y i)
  choose B hB hv using fun j => outside d hν hf hb ht (x j)
  refine ⟨C^k * (∏ i, A i) * (∏ j, B j),
    mul_pos (mul_pos (pow_pos hc _) (Finset.prod_pos fun i _ => hA i))
      (Finset.prod_pos fun j _ => hB j), ?_⟩
  intro n
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => pairing d.K Δ n (x i) (y j)
  let z := unit d ν S f
  let M (r : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => ∫ σ, Endpoint.inner z (width h r) (y i) σ *
      outer z (outerWidth (width h r) n) (x j) σ ∂ν.toMeasure
  have hm : Tendsto M atTop (𝓝 L.transpose) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      pairing_limit d hν hf hb h n (x j) (y i)
  have hd : Continuous (fun R : Matrix (Fin k) (Fin k) ℝ => R.det) := continuous_id.matrix_det
  have hlim := ((hd.tendsto _).comp hm).abs
  rw [Matrix.det_transpose] at hlim
  refine le_of_tendsto hlim ?_
  have hw := grows_width h
  filter_upwards [hw.eventually (eventually_all.mpr hu),
    ((grows n).comp hw).eventually (eventually_all.mpr hv)] with i hi hi'
  exact Endpoint.determinant_bound hν hc he (width h i) n hi hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere
end
