module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Log
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Fixed-dose pressure criterion

The upper limit is taken in the extended reals. This allows an
individual dose to have unbounded pressure, while the infimum over
positive doses still gives a single useful dose for each tolerance.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}


theorem unit_le_axial (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, Report.unit ν R ≤ C * axialUnit ν R := by
  obtain ⟨d,hd,h₁⟩ := axial_lower hν hS h
  obtain ⟨L,hL,h₂⟩ := box_upper hν hS h
  refine ⟨Real.sqrt (L/d), by positivity, ?_⟩
  filter_upwards [h₁,h₂, eventually_gt_atTop 0] with R ha hb hr
  have hz := pow_pos (show 0 < (z (mesh R)).val from (z _).property) 2
  have hm : 0 < axialSquare ν R := pos_of_mul_pos_right (hd.trans_le ha) hz.le
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hsum := Threshold.boxSum_pos hν R
  have hu : boxSum ν R ≤ L/d * ((R : ℝ)^3 * axialSquare ν R) := by
    apply le_of_mul_le_mul_left _ hz
    refine hb.trans ?_
    calc
      _ = L/d * (R : ℝ)^3 * d := by field_simp
      _ ≤ L/d * (R : ℝ)^3 * ((z (mesh R)).val ^ 2 * axialSquare ν R) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  unfold Report.unit axialUnit
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity), mul_pow,
    Real.sq_sqrt hm.le]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (R : ℝ)^3)).trans_eq (by ring)

theorem dose_profile (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, Profile ν C R (dose ν t R) := by
  obtain ⟨C,hC,hc⟩ := unit_le_axial hν hS h
  refine ⟨t*C, mul_pos ht hC, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with R hR hr
  have hu := Report.unit_pos hν hr
  have ha := pos_of_mul_pos_right (hu.trans_le hR) hC.le
  refine ⟨fun x => ?_, fun x hx => ite_eq_right hx, fun x => ?_⟩
  · unfold dose
    split <;> positivity
  unfold dose
  split
  · rw [div_le_div_iff₀ ha hu, mul_assoc]
    exact mul_le_mul_of_nonneg_left hR ht.le
  exact div_nonneg (mul_pos ht hC).le hu.le

def Criterion (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  (⨅ t : Set.Ioi (0:ℝ), limsup (fun R : ℕ => (pressure R (dose ν t.val R) : EReal)) atTop) = 0

theorem Criterion.small (hc : Criterion ν) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) : Small ν := by
  intro ε he
  have hp : 0 < Real.log (1+ε) := Real.log_pos (by linarith)
  have hi : (⨅ t : Set.Ioi (0:ℝ), limsup
      (fun R : ℕ => (pressure R (dose ν t.val R) : EReal)) atTop) < (Real.log (1+ε) : EReal) := by
    rw [show _ = (0 : EReal) from hc]
    exact_mod_cast hp
  obtain ⟨t,ht⟩ := iInf_lt_iff.mp hi
  obtain ⟨C,hC,hc⟩ := dose_profile hν hS h (show 0 < t.val from t.property)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc, eventually_lt_of_limsup_lt ht, eventually_gt_atTop 0] with R hw hr hR
  refine ⟨dose ν t.val R,hw, fun o => (pressure_iff hR hw.1 o).mpr ?_⟩
  exact (Real.exp_le_exp.mpr (EReal.coe_lt_coe_iff.mp hr).le).trans_eq (Real.exp_log (by positivity))

theorem mixes_of_support (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ w : Site → ℝ, (∀ x, 0 ≤ w x) →
      (∀ x ∉ middle R, w x = 0) → Mixes R w (C * (Real.exp (pressure R w) - 1)) := by
  obtain ⟨k,hk,hq⟩ := outside_aligned ht
  refine ⟨4*k, by positivity, fun R hr w hw hs => ?_⟩
  let o := Classical.choice (volume_nonempty hr)
  have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (pressure_nonneg hw R))
  have hp : Profile ν ((∑ x ∈ middle R, w x) * Report.unit ν R) R w := by
    refine ⟨hw, hs, fun x => ?_⟩
    rw [mul_div_cancel_right₀ _ (Report.unit_pos hν hr).ne']
    by_cases hx : x ∈ middle R
    · exact Finset.single_le_sum (fun y _ => hw y) hx
    rw [hs x hx]
    exact Finset.sum_nonneg fun y _ => hw y
  exact bounded_estimate o hr hp he ((pressure_iff hr hw o).mpr
    (by rw [add_sub_cancel])) (hq R hr o)

theorem dose_mixes (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ R : ℕ, 0 < R →
      Mixes R (dose ν t R) (C * (Real.exp (pressure R (dose ν t R)) - 1)) := by
  obtain ⟨C,hC,hc⟩ := mixes_of_support hν ht
  refine ⟨C,hC, fun t hp R hr => hc R hr _ (fun x => ?_) (fun x hx => ite_eq_right hx)⟩
  unfold dose axialUnit
  split <;> positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
