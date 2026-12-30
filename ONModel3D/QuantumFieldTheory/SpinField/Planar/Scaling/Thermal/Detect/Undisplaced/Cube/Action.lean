module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control

/-! Observables controlled in a row and its free cubes are closed under the operations of a plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Grid

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : Law} {r : ℕ} {B C : ℝ} {X Y : Observable}

namespace Controlled
open Stress.Fixed.Construction.Mesh.Grid.Controlled

theorem mono (h : Controlled β ν r B X) (hBC : B ≤ C) : Controlled β ν r C X where
  nonneg := h.nonneg.trans hBC
  bounded := h.bounded
  support := h.support
  moment μ hμ := (h.moment μ hμ).trans (pow_le_pow_left₀ h.nonneg hBC 2)

theorem mul (h : Controlled β ν r B X) (a : ℝ) :
    Controlled β ν r (|a| * B) (fun σ => a * X σ) where
  nonneg := mul_nonneg (abs_nonneg _) h.nonneg
  bounded := h.bounded.smul a
  support _ _ e := congrArg (a * ·) (h.support e)
  moment μ hμ := by
    simp only [mul_pow, integral_const_mul, sq_abs]
    exact mul_le_mul_of_nonneg_left (h.moment μ hμ) (sq_nonneg _)

theorem mul_le (h : Controlled β ν r B X) {a : ℝ} (ha : |a| ≤ C) :
    Controlled β ν r (C * B) (fun σ => a * X σ) :=
  (h.mul a).mono (mul_le_mul_of_nonneg_right ha h.nonneg)

theorem sum {ι : Type} [Fintype ι] (F : ι → Observable)
    (hB : 0 ≤ B) (h : ∀ i, Controlled β ν r B (F i)) :
    Controlled β ν r ((Fintype.card ι : ℝ) * B) (fun σ => ∑ i, F i σ) := by
  have hb := IsBoundedObservable.sum F (fun i => (h i).bounded)
  refine ⟨by positivity, hb, fun _ _ hh => Finset.sum_congr rfl
    (fun i _ => (h i).support hh), fun μ hμ => ?_⟩
  have hi (i : ι) := (bounded_sq (h i).bounded).integrable μ
  have hs (σ : SpinConfiguration 2) : (∑ i, F i σ) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, (F i σ) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1 : ℝ)) (fun i => F i σ)
  refine (integral_mono ((bounded_sq hb).integrable μ)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) hs).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ ≤ (Fintype.card ι : ℝ) * ∑ _i : ι, B ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        (h i).moment μ hμ) (Nat.cast_nonneg _)
    _ = _ := by simp [sq, mul_assoc, mul_left_comm, mul_comm]

end Controlled

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν μ : Law} {r : ℕ} {X : Observable} {B : ℝ}

namespace Controlled
open Stress.Fixed.Construction.Mesh.Grid.Controlled

theorem abs_mean (h : Controlled β ν r B X) :
    |∫ σ, X σ ∂ν.toMeasure| ≤ B := by
  refine (sq_le_sq₀ (abs_nonneg _) h.nonneg).mp ?_
  rw [sq_abs]
  exact (sq_average_le (h.bounded.integrable ν) ((bounded_sq h.bounded).integrable ν)).trans
    (h.moment ν (Or.inl rfl))

theorem center (h : Controlled β ν r B X) : Controlled β ν r (2 * B) (centered ν X) := by
  let u := ∫ σ, X σ ∂ν.toMeasure
  have hc : IsBoundedObservable (centered ν X) :=
    h.bounded.sub ⟨measurable_const, |u|, fun _ => le_rfl⟩
  have hB := h.nonneg
  refine ⟨by positivity, hc, fun _ _ he => congrArg (· - u) (h.support he), ?_⟩
  intro μ hμ
  have he (σ) : (centered ν X σ) ^ 2 ≤ 2 * (X σ ^ 2 + u ^ 2) := by
    change (X σ - u) ^ 2 ≤ _
    nlinarith [sq_nonneg (X σ + u)]
  have hi := (bounded_sq h.bounded).integrable μ
  refine (integral_mono ((bounded_sq hc).integrable μ)
    ((hi.add (integrable_const _)).const_mul _) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const,
    probReal_univ, one_smul]
  have hu : u ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (h.abs_mean.trans (le_abs_self B))
  linarith [h.moment μ hμ]

theorem average {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {F : Ω → Observable}
    (hB : 0 ≤ B) (h : ∀ ω, Controlled β ν r B (F ω))
    (hm : Measurable fun p : Ω × SpinConfiguration 2 => F p.1 p.2)
    {L : ℝ} (hb : ∀ ω σ, |F ω σ| ≤ L) :
    Controlled β ν r B (fun σ => ∫ ω, F ω σ ∂P.toMeasure) := by
  have hv (ω σ) : ‖F ω σ‖ ≤ L := (Real.norm_eq_abs _).le.trans (hb _ _)
  have hw (ω σ) : ‖(F ω σ) ^ 2‖ ≤ L ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv ω σ) 2
  have hc : IsBoundedObservable (fun σ => ∫ ω, F ω σ ∂P.toMeasure) := by
    refine ⟨(hm.stronglyMeasurable.integral_prod_left' (μ := P.toMeasure)).measurable,
      L, fun σ => ?_⟩
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P.toMeasure) (f := fun ω => F ω σ)
        (C := L) (.of_forall fun ω => hv ω σ)
  refine ⟨hB, hc, fun _ _ he =>
    integral_congr_ae (.of_forall fun ω => (h ω).support he), fun μ hμ => ?_⟩
  have hi : Integrable (fun p : Ω × SpinConfiguration 2 => (F p.1 p.2) ^ 2)
      (P.toMeasure.prod μ.toMeasure) :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (L ^ 2)
      (.of_forall fun p => hw p.1 p.2)
  have hs (σ) : (∫ ω, F ω σ ∂P.toMeasure) ^ 2 ≤ ∫ ω, (F ω σ) ^ 2 ∂P.toMeasure := by
    have he : Measurable (fun ω => F ω σ) :=
      hm.comp (measurable_id.prodMk measurable_const)
    exact sq_average_le (Integrable.of_bound he.aestronglyMeasurable L
      (.of_forall fun ω => hv ω σ))
      (Integrable.of_bound (he.pow_const 2).aestronglyMeasurable (L ^ 2)
        (.of_forall fun ω => hw ω σ))
  refine (integral_mono ((bounded_sq hc).integrable μ) hi.integral_prod_right hs).trans ?_
  refine (integral_integral_swap (f := fun ω σ => (F ω σ) ^ 2) hi).symm.le.trans ?_
  refine (integral_mono hi.integral_prod_left (integrable_const (B ^ 2))
    (fun ω => (h ω).moment μ hμ)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

end Controlled

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid
end
