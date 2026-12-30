module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order
import Mathlib.Tactic.Linarith

/-! A positive operator that commutes with all restrictions maps nonnegative functions
to nonnegative functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar (positive)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
  (cut cut_ae cut_adjoint cut_mul multiplier multiplier_ae commute_local)
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

local notation "L" => Lp ℂ 2 μ

/-- A positive operator that commutes with all restrictions keeps the cone. -/
theorem keeps_of_commute {T : L →L[ℂ] L} (hT : T.IsPositive)
    (hc : ∀ s hs, Commute T (cut μ s hs)) : Keeps T := by
  intro x hx
  let g (n : ℕ) (z : X) : ℂ := if (x z).re ≤ n then (Real.sqrt (x z).re : ℂ) else 0
  have hm : Measurable fun z => (x z).re := Complex.measurable_re.comp (Lp.stronglyMeasurable x).measurable
  have hs (n : ℕ) : MeasurableSet {z | (x z).re ≤ n} := measurableSet_le hm measurable_const
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.ite (hs n) (Complex.measurable_ofReal.comp hm.sqrt) measurable_const
  have hb (n : ℕ) : ∃ K : ℝ, ∀ z, ‖g n z‖ ≤ K := ⟨Real.sqrt n, fun z => by
    by_cases h : (x z).re ≤ n
    · rw [show g n z = (Real.sqrt (x z).re : ℂ) from ite_eq_left h, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt h
    · rw [show g n z = 0 from ite_eq_right h, norm_zero]
      exact Real.sqrt_nonneg _⟩
  let M (n : ℕ) := multiplier μ (g n) (hg n) (hb n)
  have hM (n : ℕ) : Commute T (M n) := commute_local μ id measurable_id T hc (g n) (hg n) (hb n)
  have hself (n : ℕ) : (M n).adjoint = M n := by
    refine ContinuousLinearMap.ext fun y => ?_
    rw [QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.multiplier_adjoint]
    apply Lp.ext
    filter_upwards [multiplier_ae μ (fun z => star (g n z)) _ _ y, multiplier_ae μ (g n) (hg n) (hb n) y] with z h₁ h₂
    rw [h₁, h₂]
    congr 1
    by_cases h : (x z).re ≤ n <;> simp [g, h]
  have hroot (n : ℕ) : M n (M n (one μ)) = cut μ _ (hs n) x := by
    apply Lp.ext
    filter_upwards [hx, multiplier_ae μ (g n) (hg n) (hb n) (M n (one μ)),
      multiplier_ae μ (g n) (hg n) (hb n) (one μ), one_ae (μ := μ), cut_ae μ _ (hs n) x] with z h₀ h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, mul_one]
    by_cases h : (x z).re ≤ n
    · rw [Set.indicator_of_mem (show z ∈ {z | (x z).re ≤ n} from h),
        show g n z = (Real.sqrt (x z).re : ℂ) from ite_eq_left h, ← Complex.ofReal_mul,
        Real.mul_self_sqrt h₀.1]
      exact Complex.ext rfl h₀.2.symm
    · rw [Set.indicator_of_notMem (show z ∉ {z | (x z).re ≤ n} from h),
        show g n z = 0 from ite_eq_right h, mul_zero]
  have hp (n : ℕ) : cut μ _ (hs n) (T x) ∈ positive μ := by
    rw [show cut μ _ (hs n) (T x) = T (cut μ _ (hs n) x) from
      (DFunLike.congr_fun (hc _ (hs n)).eq x).symm, ← hroot]
    refine positive_of_cut fun s ms => ?_
    let v := cut μ s ms (M n (one μ))
    have hcm : Commute (cut μ s ms) (M n) :=
      commute_local μ id measurable_id _ (fun t ht => by
        change _ * _ = _ * _
        rw [show cut μ (id ⁻¹' t) (measurable_id ht) = cut μ t ht from rfl, cut_mul, cut_mul]
        congr 1
        exact Set.inter_comm _ _) (g n) (hg n) (hb n)
    have he : ⟪cut μ s ms (one μ), T (M n (M n (one μ)))⟫_ℂ = ⟪v, T v⟫_ℂ := by
      have e₁ : T (M n (M n (one μ))) = M n (T (M n (one μ))) := DFunLike.congr_fun (hM n).eq (M n (one μ))
      have e₂ : T v = cut μ s ms (T (M n (one μ))) := DFunLike.congr_fun (hc s ms).eq (M n (one μ))
      have e₃ : M n (cut μ s ms (one μ)) = v := (DFunLike.congr_fun hcm.eq (one μ)).symm
      have e₄ : cut μ s ms v = v := DFunLike.congr_fun (cut_split (μ := μ) s ms).1 (M n (one μ))
      rw [e₁, e₂, ← hself n, (M n).adjoint_inner_right, e₃, ← cut_adjoint μ s ms,
        (cut μ s ms).adjoint_inner_right, e₄]
    rw [he]
    have h := hT.inner_nonneg_right v
    exact ⟨(Complex.le_def.mp h).1, (Complex.le_def.mp h).2.symm⟩
  have hall := ae_all_iff.mpr hp
  filter_upwards [hall, ae_all_iff.mpr fun n => cut_ae μ _ (hs n) (T x)] with z h₁ h₂
  obtain ⟨n, hn⟩ := exists_nat_ge (x z).re
  have h := h₁ n
  rwa [h₂ n, Set.indicator_of_mem (show z ∈ {z | (x z).re ≤ n} from hn)] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
