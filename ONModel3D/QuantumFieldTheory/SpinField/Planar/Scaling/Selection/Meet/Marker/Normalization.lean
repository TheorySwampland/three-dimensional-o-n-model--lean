module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Product

/-! Uniform subproduct bounds with the true normalizing pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {I : Type} {μ : Measure Ω}
    {L : I → ℕ} {e U : I → ℕ → Ω → ℝ} {A B C ρ : ℝ}
    {V : I → Ω → ℝ} {s : I → ℝ} {S : Finset I}

/-- Square-integrability and the actual second moment of one reading. -/
def Second (μ : Measure Ω) (X : Ω → ℝ) (C : ℝ) : Prop :=
  MemLp X 2 μ ∧ (∫ x, X x ^ 2 ∂μ) ≤ C ^ 2

omit [MeasurableSpace Ω] in
theorem word_scale (S : Finset I) (s : I → ℝ) (V : I → Ω → ℝ) (x : Ω) :
    word S (fun i z => s i * V i z) x = (∏ i ∈ S, s i) * word S V x :=
  prod_mul_distrib

/-- Passing from the sphere unit to the reference-pair unit costs a
bounded factor for each retained leg. -/
theorem Family.normalized [Fintype I] [IsFiniteMeasure μ]
    (h : Family μ L e U A C ρ) (s : I → ℝ)
    (hv : ∀ i, Measurable (V i)) (hs : ∀ i ∈ S, V i =ᵐ[μ] fun x => s i * U i 0 x)
    (hb : ∀ i ∈ S, s i ^ 2 * (C / (1 - A * ρ)) ≤ B ^ 2) :
    Second μ (word S V) (B ^ S.card) := by
  classical
  let M := C / (1 - A * ρ)
  have hm : 0 ≤ M := div_nonneg h.cap (sub_pos.mpr h.small).le
  have hw : (fun x => word S V x ^ 2) =ᵐ[μ] fun x =>
      (∏ i ∈ S, s i) ^ 2 * (∏ i ∈ S, U i 0 x) ^ 2 := by
    filter_upwards [(eventually_all_finset S).mpr hs] with x hx
    change (∏ i ∈ S, V i x) ^ 2 = _
    rw [prod_congr rfl hx, prod_mul_distrib, mul_pow]
  have hi : Integrable (fun x => (∏ i ∈ S, U i 0 x) ^ 2) μ := by
    simpa only [weight, portions, Pi.zero_apply, range_zero, prod_empty, prod_const_one,
      one_mul] using
      (show Integrable (fun x => weight e U S 0 x) μ from h.integrable S 0 (fun _ => Nat.zero_le _))
  have hmeas : Measurable (word S V) := Finset.measurable_prod S fun i _ => hv i
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
    ((hi.const_mul _).congr hw.symm), ?_⟩
  rw [integral_congr_ae hw, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (h.subproduct S) (sq_nonneg _)).trans
  have hle := prod_le_prod₀ (s := S) (fun i _ => mul_nonneg (sq_nonneg (s i)) hm) hb
  rw [prod_mul_distrib, prod_const, prod_const, prod_pow, ← pow_mul B, mul_comm 2, pow_mul B] at hle
  exact hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
