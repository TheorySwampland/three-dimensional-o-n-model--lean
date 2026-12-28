module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Annuli
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Restore

/-! Use the same annuli for arbitrary mixtures of marker and
point legs and allow a different real normalizing factor per leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open Marker MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {I : Type} [Fintype I] {S T : Finset I} {g v : I → Ω → ℝ} {B D : ℝ}

/-- The initial annulus representative of each point or raw marker may
be in a different sphere unit. Only the change of unit at the start is
charged to the final product. -/
def Cover (μ : Measure Ω) (S : Finset I) (g : I → Ω → ℝ) (B : ℝ) : Prop :=
  ∃ (e U : I → ℕ → Ω → ℝ) (A C ρ : ℝ) (u : I → ℝ), Annuli μ e U A C ρ ∧
    ∀ i ∈ S, g i =ᵐ[μ] u i • U i 0 ∧ u i ^ 2 * (C / (1 - A*ρ)) ≤ B^2

omit [IsFiniteMeasure μ] [Fintype I] in
private theorem scaled (S : Finset I) (s : I → ℝ) (f g : I → Ω → ℝ)
    (he : ∀ i ∈ S, g i =ᵐ[μ] s i • f i) :
    word S g =ᵐ[μ] (∏ i ∈ S, s i) • word S f := by
  filter_upwards [(eventually_all_finset S).mpr he] with x hx
  change (∏ i ∈ S, g i x) = (∏ i ∈ S, s i) * (∏ i ∈ S, f i x)
  rw [← prod_mul_distrib]
  exact prod_congr rfl hx

theorem Cover.second (h : Cover μ S g B) (hT : T ⊆ S) :
    Second μ (word T g) (B ^ T.card) := by
  obtain ⟨e,U,A,C,ρ,u,ha,hu⟩ := h
  let M := C / (1-A*ρ)
  have h₀ : 0 ≤ M := div_nonneg ha.cap (sub_pos.mpr ha.small).le
  have h₁ := ha.family.second (B := √M) (f := fun i => U i 0) T
    (fun _ _ => ha.single.measured _ _) (fun _ _ => EventuallyEq.rfl)
    (Real.sq_sqrt h₀).symm.le
  have he := scaled T u (fun i => U i 0) g fun i hi => (hu i (hT hi)).1
  refine ⟨(h₁.1.const_smul _).ae_eq he.symm, ?_⟩
  have he' : (fun x => word T g x ^ 2) =ᵐ[μ]
      fun x => (∏ i ∈ T, u i) ^ 2 * word T (fun i => U i 0) x ^ 2 := by
    filter_upwards [he] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [integral_congr_ae he', integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg _)).trans ?_
  have hb := prod_le_prod₀ (s := T) (fun i _ => mul_nonneg (sq_nonneg (u i)) h₀)
    (fun i hi => (hu i (hT hi)).2)
  rw [prod_mul_distrib, prod_const, prod_const, prod_pow, ← pow_mul B,
    mul_comm 2, pow_mul B] at hb
  rw [← pow_mul (√M), mul_comm T.card 2, pow_mul, Real.sq_sqrt h₀]
  exact hb

theorem Cover.change (h : Cover μ S g B) (hT : T ⊆ S) (hB : 0 ≤ B)
    (s : I → ℝ) (hs : ∀ i ∈ T, |s i| ≤ D) (he : ∀ i ∈ T, v i =ᵐ[μ] s i • g i) :
    Second μ (word T v) ((D*B)^T.card) := by
  have hb := scaled T s g v he
  have hc := multiply (∏ i ∈ T, s i) (h.second hT) (pow_nonneg hB _)
  refine ⟨hc.1.ae_eq hb.symm, ?_⟩
  have hd : |∏ i ∈ T, s i| ≤ D^T.card := by
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) hs).trans_eq (prod_const _)
  rw [integral_congr_ae (show (fun x => word T v x ^ 2) =ᵐ[μ]
    fun x => ((∏ i ∈ T, s i) • word T g) x ^ 2 from
      hb.mono fun _ h₀ => congrArg (· ^ 2) h₀), mul_pow]
  exact hc.2.trans (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (pow_nonneg hB _))
    (mul_le_mul_of_nonneg_right hd (pow_nonneg hB _)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
