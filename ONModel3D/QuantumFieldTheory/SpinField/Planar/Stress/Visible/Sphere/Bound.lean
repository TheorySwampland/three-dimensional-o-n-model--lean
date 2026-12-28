module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Isometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Taylor

/-! Sum the plane bounds for the finitely many surviving Taylor
coefficients. The factor ρ⁻ᵏ from the normalized motion cancels the
additional ρᵏ gained by the k-th derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Stress.Geometry

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {c : Part} {a : Word} {m : ℕ}

open Gap.Visitor (power)

def Estimates (K : Kernel 2) (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) (c : Part) : Prop :=
  ∀ k : ℕ, PlaneBound K p k (fun _ l => power Δ 0 k (Gap.target G c l))

theorem coeff_nonneg (hρ : 0 < ρ) (k : ℕ) : 0 ≤ coeff ρ 1 k := by
  unfold coeff
  positivity

theorem coeff_cancel (hρ : 0 < ρ) (p C N : ℝ) (k : ℕ) :
    coeff ρ 1 k * (C * ρ ^ ((k : ℝ) - p) * N) =
      C / (k.factorial : ℝ) * ρ ^ (-p) * N := by
  rw [coeff, mul_one, Real.rpow_sub hρ, Real.rpow_natCast, Real.rpow_neg hρ.le, inv_pow]
  have hk := Nat.factorial_pos k
  have hp := (Real.rpow_pos_of_pos hρ p).ne'
  field_simp

def ClearBound (K : Kernel 2) (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ) (c : Part)
    (ρ C : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → Word) (u : ι → ℝ), (∀ i, Clear (a i)) →
    |∑ i, u i * Gap.target G c (a i).label (exterior ρ (a i))| ≤
      C * ρ^(-p) * ‖∑ i, u i • radialVector (magneticExtension K) Δ ρ (a i)‖

theorem expansion_sum (h : Analytic G c) (hz : VanishesAbove G Δ p c)
    (hρ : 0 < ρ) {ι : Type} [Fintype ι] (a : ι → Word) (u : ι → ℝ)
    (ha : ∀ i, Clear (a i)) :
    ∑ i, u i * Gap.target G c (a i).label (exterior ρ (a i)) =
      ∑ k ∈ Finset.range (⌊p⌋₊ + 1), coeff ρ 1 k *
        ∑ i, u i * weight Δ ρ 1 (a i) *
          power Δ 0 k (Gap.target G c (a i).label) (motion ρ 1 (a i)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (⌊p⌋₊ + 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exact_expansion h hz (ha i) hρ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem clear_bound (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h : Analytic G c) (hz : VanishesAbove G Δ p c) (he : Estimates K G Δ p c) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R → ClearBound K G Δ p c ρ C := by
  unfold Estimates PlaneBound at he
  choose C R hC hR hest using he
  let S := Finset.range (⌊p⌋₊ + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨k₀, _, hmin⟩ := Finset.exists_min_image S R hS
  have hp (k : ℕ) : 0 < C k / (k.factorial : ℝ) :=
    div_pos (hC k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  refine ⟨∑ k ∈ S, C k / (k.factorial : ℝ), R k₀, Finset.sum_pos (fun k _ => hp k) hS,
    hR k₀, ?_⟩
  intro ρ hρ hr ι _ a u ha
  rw [expansion_sum h hz hρ a u ha, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have ht := hest k ρ hρ (hr.trans_le (hmin k hk)) (fun i => push hρ (a i))
    (fun i => u i * weight Δ ρ 1 (a i))
  rw [planeNorm_push hc hρ] at ht
  rw [abs_mul, abs_of_nonneg (coeff_nonneg hρ k)]
  exact (mul_le_mul_of_nonneg_left ht (coeff_nonneg hρ k)).trans_eq (coeff_cancel hρ p _ _ k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
