module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition

/-! Arbitrarily high powers in the mirror comparison allow a fixed
moment loss in the norm of the readings. All comparisons are made
at fixed scale ratios before taking the scale ratio to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage prediction)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

open Truncate (high high_nonneg high_pow Strong)
open Stress.Fixed.Shell (mirror)

variable {q J L : ℕ} {A B β : ℝ} {F : Observable}

theorem high_bound (hq : 0 < q) (hF : Continuous F)
    (h : ∀ σ, |gibbsAverage β (box (L-1)) F σ| ≤ A) :
    high β q F L ^ q ≤ A^(q-1) * prediction β F L := by
  rw [high_pow β hq,Detect.prediction,← integral_const_mul]
  have hc := (continuous_update (β := β) (box (L-1)) hF).abs
  refine integral_mono ((IsBoundedObservable.of_continuous (hc.pow q)).integrable _)
    ((IsBoundedObservable.of_continuous (hc.const_mul _)).integrable _) fun σ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (h σ) (q-1)) (abs_nonneg _))
  rw [← pow_succ,Nat.sub_add_cancel hq]

theorem first_bound (h : ∀ σ, |gibbsAverage β (box (L-1)) F σ| ≤ A) :
    prediction β F L ≤ A := by
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_const A) (Eventually.of_forall h) :
    (∫ σ, |gibbsAverage β (box (L-1)) F σ| ∂(Detect.freeCube β L).toMeasure) ≤ _).trans_eq ?_
  simp

namespace Scale

variable {m : Scale ν S hS p Q} {X : ℕ → Observable} {l : ℕ → Observable → ℝ}

/-- Any fixed polynomial growth up to degree six can be used here. -/
structure Growth (m : Scale ν S hS p Q) (q : ℕ) (l : ℕ → Observable → ℝ) : Prop where
  order : 0 < q
  reader : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i)
  power : ∃ C > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∀ᶠ i in atTop,
    Strong (m.β i) q (l i) (k*m.u i) (C * (k:ℝ)^6)

theorem Decays.prediction_bound (h : m.Decays X J) (hX : m.Localized X) :
    ∃ C > (0:ℝ), ∀ k : ℕ, 4 ≤ k → ∀ᶠ i in atTop,
      (k:ℝ)^J * prediction (m.β i) (X i) (k*m.u i) ≤ C := by
  obtain ⟨A,hA,ha⟩ := hX.controls
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨C,hC,hc⟩ := Detect.transfer Current.bounded_twist (p := (J:ℝ)) (by positivity)
  refine ⟨C * (2^J * A + B),by positivity,fun k hk => ?_⟩
  filter_upwards [ha,hb k,m.rows] with i hi hi' hr
  have hu := m.pos i
  have hu' : (0:ℝ) < m.u i := Nat.cast_pos.mpr hu
  have hL : 2 * (2 * m.u i) ≤ k * m.u i := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hk
  have h₁ := first_bound (hi.2 _ le_rfl)
  have h₂ : ∀ s, 2*(2*m.u i) ≤ s → s ≤ k*m.u i →
      (s:ℝ)^J * mirror (m.law i) (X i) s ≤ B * (m.u i:ℝ)^J := by
    intro s hs hs'
    have he := hi' s (by omega) hs'
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he
    exact he
  have ht := hc _ _ hr _ _ _ (B * (m.u i:ℝ)^J) (by omega) hL (hX.cont i) hi.1
    (by positivity) (by simpa only [Real.rpow_natCast] using h₂)
  simp only [Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at ht
  refine le_of_mul_le_mul_right ?_ (pow_pos hu' J)
  rw [mul_right_comm ((k:ℝ)^J)]
  exact ht.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl) hC.le).trans_eq (by ring))

theorem Growth.vanish (hl : m.Growth q l) (hX : m.Localized X)
    (hd : m.Decays X (6*q+1)) : Tendsto (fun i => l i (X i)) atTop (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := hX.controls
  obtain ⟨B,hB,hb⟩ := hd.prediction_bound hX
  obtain ⟨C,hC,hc⟩ := hl.power
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 4).and
    ((tendsto_const_div_atTop_nhds_zero_nat (C^q * A^(q-1) * B)).eventually_lt_const
      (pow_pos hε q))).exists
  have h₂ : 2 ≤ k := by omega
  have h₀ : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  filter_upwards [ha,hb k hk,hc k h₂] with i hi hi' h
  have hus := Nat.mul_le_mul_right (m.u i) h₂
  have h₁ := h _ (hX.cont i) (hi.1.mono (Finset.coe_subset.mpr (Cut.box_subset hus)))
  have ht := high_bound hl.order (hX.cont i) (hi.2 _ hus)
  rw [Real.dist_eq,sub_zero]
  apply lt_of_pow_lt_pow_left₀ q hε.le
  refine (pow_le_pow_left₀ (abs_nonneg _) h₁ q).trans_lt (lt_of_le_of_lt ?_ hk')
  rw [mul_pow,le_div_iff₀ h₀]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) h₀.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ C^q * A^(q-1)))
  rw [mul_pow C,pow_succ (k:ℝ) (6*q),pow_mul (k:ℝ) 6 q]
  ring

theorem Growth.bounded (hl : m.Growth q l) (hX : m.Localized X) :
    ∃ D : ℝ, ∀ᶠ i in atTop, |l i (X i)| ≤ D := by
  obtain ⟨A,hA,ha⟩ := hX.controls
  obtain ⟨C,hC,hc⟩ := hl.power
  refine ⟨C * ((2:ℕ):ℝ)^6 * A,?_⟩
  filter_upwards [ha,hc 2 le_rfl] with i hi h
  refine (h _ (hX.cont i) hi.1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply le_of_pow_le_pow_left₀ hl.order.ne' hA.le
  refine (high_bound hl.order (hX.cont i) (hi.2 _ le_rfl)).trans ?_
  refine (mul_le_mul_of_nonneg_left (first_bound (hi.2 _ le_rfl)) (by positivity : 0 ≤ A^(q-1))).trans_eq ?_
  rw [← pow_succ,Nat.sub_add_cancel hl.order]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
