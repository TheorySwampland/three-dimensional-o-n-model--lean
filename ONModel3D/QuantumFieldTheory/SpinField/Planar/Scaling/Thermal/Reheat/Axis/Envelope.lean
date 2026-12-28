module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! A common two-power bound for every law in the heated family.
At small distance the bound is transferred before taking the limit
of the temperature sequence. At large distance spectral order suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set StatisticalMechanics.PhaseDiagram
open Equator.Rigid (line)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C)

include hS hg hη hc hC

theorem order (hP : P ∈ family S) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    0 < line P y ∧ line P y ≤ line P x := by
  have hl := physical hS hg hη hc hC hP
  have ht := hx.trans_le hy
  refine ⟨(strict (hg.orbit hη hc hC hS hP).strict).positive _ ht,?_⟩
  rw [← hl.reads _ ht,← hl.reads _ hx]
  exact integral_mono_ae (hl.damp _ ht) (hl.damp _ hx) (hl.energy.mono fun _ hu =>
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hy hu)))

theorem near :
    ∃ D > (0:ℝ), ∀ P ∈ family S, ∀ t ∈ Ioc (0:ℝ) 1, t^2 * profile P t ≤ D := by
  obtain ⟨n,_,D,_,_,hD,hax⟩ := hg.axial_bounds hη hc hC
  refine ⟨D,hD,?_⟩
  rintro P ⟨b,a,z,h⟩ t ⟨ht,ht'⟩
  let r (i : ℕ) := (distance (a i) 1 : ℝ) / distance (a i) t
  let f (i : ℕ) := Reheat.observation (b i) (a i) (z i)
  have hr : Tendsto r atTop (𝓝 (1/t)) := by
    refine ((distance_limit h.fine one_pos).div (distance_limit h.fine ht) ht.ne').congr ?_
    exact fun i => mul_div_mul_left _ _ (a i).property.ne'
  have he : ∀ᶠ i in atTop, f i t ≤ D * r i ^ (3/2-η) * f i 1 := by
    filter_upwards [(distance_top h.fine ht).eventually_ge_atTop n,
      h.mass.eventually_le_const zero_lt_one] with i hn hi
    have ha := inv_pos.mpr (a i).property
    have hm : (distance (a i) 1 : ℝ) * m (b i) ≤ 1 := by
      rw [distance,one_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le ha.le)
        (m_nonneg (Length.in_band (b i).property))).trans hi
    have hl := Nat.floor_mono (mul_le_mul_of_nonneg_right ht' ha.le)
    dsimp only [f,r,Reheat.observation]
    rw [mul_left_comm (D * _)]
    exact mul_le_mul_of_nonneg_left (hax _ (b i).property _ _ hn hl hm).2 (sq_nonneg _)
  have hv := le_of_tendsto_of_tendsto (h.axis hS hg hη hc ht)
    (((hr.rpow_const (p := 3/2-η) (.inl (by positivity))).const_mul D).mul
      (h.axis hS hg hη hc one_pos)) he
  rw [h.profile_one hS hg hη hc,mul_one] at hv
  have hu := Real.rpow_le_rpow_of_exponent_le ((one_le_div ht).mpr ht')
    (show 3/2-η ≤ (2:ℝ) by linarith)
  rw [Real.rpow_two] at hu
  refine (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hu hD.le))
    (sq_nonneg _)).trans_eq ?_
  field_simp

theorem envelope : ∃ B ≥ (0:ℝ), ∀ P ∈ family S, ∀ t > (0:ℝ),
    t^2 * line P t ≤ B * (1+t^2) := by
  obtain ⟨D,hD,hh⟩ := near hS hg hη hc hC
  refine ⟨D+1,by positivity,fun P hP t ht => ?_⟩
  rcases le_total t 1 with he | he
  · have hu := hh P hP t ⟨ht,he⟩
    rw [component P ht] at hu
    nlinarith only [hu,hD,sq_nonneg t,mul_nonneg hD.le (sq_nonneg t)]
  have hu := (order hS hg hη hc hC hP one_pos he).2
  obtain ⟨_,_,_,h⟩ := hP
  have hi := h.profile_one hS hg hη hc
  rw [component P one_pos] at hi
  nlinarith only [hD,sq_nonneg t,mul_nonneg hD.le (sq_nonneg t),
    mul_le_mul_of_nonneg_left hu (sq_nonneg t),congrArg (t^2 * ·) hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
