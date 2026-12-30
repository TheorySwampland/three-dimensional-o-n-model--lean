module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Side
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sign

/-! Operators that commute with all restrictions to measurable sets commute with each
other. On a board it is enough to commute with the restrictions of both sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Product (cut cut_ae cut_mul multiplier multiplier_ae commute_generated)
open MeasureTheory Set
open scoped InnerProductSpace

section Measure
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
local notation "L" => Lp ℂ 2 μ

/-- The part of a vector where its values are bounded by n. -/
private noncomputable def low (x : L) (n : ℕ) (z : X) : ℂ := {z | ‖x z‖ ≤ n}.indicator (fun z => x z) z

omit [IsFiniteMeasure μ] in
private theorem low_measurable (x : L) (n : ℕ) : Measurable (low x n) :=
  (Lp.stronglyMeasurable x).measurable.indicator
    (measurableSet_le (Lp.stronglyMeasurable x).measurable.norm measurable_const)

omit [IsFiniteMeasure μ] in
private theorem low_bound (x : L) (n : ℕ) : ∃ K : ℝ, ∀ z, ‖low x n z‖ ≤ K := by
  refine ⟨n, fun z => ?_⟩
  by_cases h : ‖x z‖ ≤ n
  · rwa [low, indicator_of_mem (by exact h)]
  · rw [low, indicator_of_notMem (by exact h), norm_zero]
    exact n.cast_nonneg

/-- An operator commuting with restrictions acts by multiplication with its value at one. -/
private theorem act_low {T : L →L[ℂ] L} (hT : ∀ s hs, Commute T (cut μ s hs)) (x : L) (n : ℕ) :
    ∀ᵐ z ∂μ, ‖x z‖ ≤ n → T x z = x z * T (one μ) z := by
  let s := {z | ‖x z‖ ≤ n}
  have hs : MeasurableSet s := measurableSet_le (Lp.stronglyMeasurable x).measurable.norm measurable_const
  have h₁ : cut μ s hs x = multiplier μ (low x n) (low_measurable x n) (low_bound x n) (one μ) := by
    refine Lp.ext ?_
    filter_upwards [cut_ae μ s hs x, multiplier_ae μ (low x n) (low_measurable x n) (low_bound x n) (one μ),
      one_ae (μ := μ)] with z e₁ e₂ e₃
    rw [e₁, e₂, e₃, mul_one]
    rfl
  have h₂ : Commute T (multiplier μ (low x n) (low_measurable x n) (low_bound x n)) :=
    Planar.Recovery.Plane.Arm.Product.commute_local μ id measurable_id T hT (low x n) (low_measurable x n) (low_bound x n)
  have h₃ : cut μ s hs (T x) = multiplier μ (low x n) (low_measurable x n) (low_bound x n) (T (one μ)) := by
    have e₁ := DFunLike.congr_fun (hT s hs).eq x
    have e₂ := DFunLike.congr_fun h₂.eq (one μ)
    change T (cut μ s hs x) = cut μ s hs (T x) at e₁
    change T (multiplier μ _ _ _ (one μ)) = multiplier μ _ _ _ (T (one μ)) at e₂
    rw [← e₁, h₁, e₂]
  filter_upwards [cut_ae μ s hs (T x), multiplier_ae μ (low x n) (low_measurable x n) (low_bound x n) (T (one μ))]
    with z e₁ e₂ hz
  have e₃ : s.indicator (⇑(T x)) z = low x n z * T (one μ) z := by rw [← e₁, h₃, e₂]
  have hz' : z ∈ s := hz
  rwa [indicator_of_mem hz', low, indicator_of_mem (by exact hz)] at e₃

private theorem act {T : L →L[ℂ] L} (hT : ∀ s hs, Commute T (cut μ s hs)) (x : L) :
    ∀ᵐ z ∂μ, T x z = x z * T (one μ) z := by
  filter_upwards [ae_all_iff.mpr (act_low hT x)] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x z‖
  exact hz n hn

theorem commute_of_cuts {S T : L →L[ℂ] L} (hS : ∀ s hs, Commute S (cut μ s hs))
    (hT : ∀ s hs, Commute T (cut μ s hs)) : Commute S T := by
  refine ContinuousLinearMap.ext fun x => Lp.ext ?_
  change ⇑(S (T x)) =ᵐ[μ] ⇑(T (S x))
  filter_upwards [act hS (T x), act hT x, act hT (S x), act hS x] with z e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃, e₄]
  ring

end Measure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {X Y : Set ℂ}

/-- An operator that commutes with the restrictions of both sides is a multiplier. -/
theorem Board.capture (B : Board M D P X Y) (hD : D.commutant = D) {Q : H →L[ℂ] H}
    (h₁ : ∀ s hs, Commute Q (B.E.conjStarAlgEquiv (cut B.T.law (sideA ⁻¹' s) (sideA_measurable hs))))
    (h₂ : ∀ s hs, Commute Q (B.E.conjStarAlgEquiv (cut B.T.law (sideB ⁻¹' s) (sideB_measurable hs)))) : Q ∈ D := by
  have hc (s) (hs) : Commute (B.flat Q) (cut B.T.law s hs) := by
    let R : Set (Set (Planar.Recovery.Plane.Arm.Product.Code × Planar.Recovery.Plane.Arm.Product.Code ×
        Planar.Recovery.Plane.Arm.Product.Code)) :=
      {u | ∃ s t, MeasurableSet s ∧ MeasurableSet t ∧ sideA ⁻¹' s ∩ sideB ⁻¹' t = u}
    have hgen : (inferInstance : MeasurableSpace _) = MeasurableSpace.generateFrom R := by
      refine le_antisymm (sides_generate.trans (sup_le ?_ ?_)) (MeasurableSpace.generateFrom_le ?_)
      · rintro _ ⟨s, hs, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨s, univ, hs, .univ, inter_univ _⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨univ, s, .univ, hs, univ_inter _⟩
      · rintro _ ⟨s, t, hs, ht, rfl⟩
        exact (sideA_measurable hs).inter (sideB_measurable ht)
    have hpi : IsPiSystem R := by
      rintro _ ⟨s, t, hs, ht, rfl⟩ _ ⟨s', t', hs', ht', rfl⟩ -
      exact ⟨s ∩ s', t ∩ t', hs.inter hs', ht.inter ht', by rw [preimage_inter, preimage_inter, inter_inter_inter_comm]⟩
    refine commute_generated B.T.law (B.flat Q) hgen hpi ?_ s hs
    rintro _ ⟨s, t, hs, ht, rfl⟩ _
    have e₁ := B.flat_commute.mpr (h₁ s hs)
    have e₂ := B.flat_commute.mpr (h₂ t ht)
    rw [B.flat_back] at e₁ e₂
    rw [← cut_mul B.T.law _ _ (sideA_measurable hs) (sideB_measurable ht)]
    exact e₁.mul_right e₂
  rw [← hD, VonNeumannAlgebra.mem_commutant_iff]
  intro A hA
  have hA' (s) (hs) : Commute (B.flat A) (cut B.T.law s hs) := by
    have h₃ : Commute A (B.E.conjStarAlgEquiv (cut B.T.law s hs)) :=
      VonNeumannAlgebra.mem_commutant_iff.mp (hD.ge (B.cuts s hs)) A hA
    have h₄ := B.flat_commute.mpr h₃
    rwa [B.flat_back] at h₄
  exact B.flat_commute.mp (commute_of_cuts hA' hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
