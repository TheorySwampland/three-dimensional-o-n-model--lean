module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Pairs

/-! # Wick control of a weighted cylinder word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

open NonGaussian.Pairing Scaling.Collision

private theorem weighted_cylinder {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)}
    {Δ : ℝ} (l : Fin n → Fin 2) (x : Config 2 n) {L : ℝ} (hL : 1 ≤ L)
    (hk : spin G n l x ≤ pairSum (sameColor l
      (fun i j => powerKernel Δ (x i) (x j))) Finset.univ)
    {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ 1)
    (hr : ∀ i, (∑ j, b j * edge Δ (x i) (x j)) ≤ L) :
    (∏ i, b i) * cylinder G Δ l x ≤ L ^ n := by
  let w := fun i => b i * mass Δ (x i)
  let A := sameColor l (fun i j => powerKernel Δ (x i) (x j))
  have hw (i) : 0 ≤ w i := mul_nonneg (hb i) (mass_nonneg _ _)
  have ha (i j) : 0 ≤ A i j := by
    unfold A sameColor powerKernel
    split
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    · exact le_rfl
  have he (i j) : w i * w j * A i j ≤ b j * edge Δ (x i) (x j) := by
    have hp := mul_nonneg (hb j) (edge_nonneg Δ (x i) (x j))
    unfold A sameColor
    split
    · refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left hp (hb' i))
      unfold w edge powerKernel
      simp only [interaction_radius]
      ring
    · rw [mul_zero]; exact hp
  have hu (i) := (Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j).trans (hr i)
  rw [cylinder, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_left hk (Finset.prod_nonneg fun i _ => hw i)).trans ?_
  simpa only [Fin.prod_const] using pair_bound hL ha hw hu Finset.univ

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z₀ : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
  {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem norm_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ))
    (a : Word) {b : Fin a.length → ℝ} (hb : Control Δ a b)
    (hs : ∀ j, radius (a.point j) ≤ 1/2) :
    (∏ i, b i) * ‖basis G Δ a‖ ≤ price Δ ^ a.length := by
  have hΔ : 0 < Δ := by linarith only [h.lower]
  have hd := a.joint_distinct a
  have he : spin G _ (Fin.append a.label a.label) (Fin.append a.outer a.point) =
      K _ (Fin.append a.label a.label) (Fin.append a.outer a.point) := hG _ _ _ hd
  have hk := he.trans_le (Wick.kernel hν hS h _ _ hd).2
  have hl (i : Fin (a.length+a.length)) : 0 ≤ Fin.append b b i ∧ Fin.append b b i ≤ 1 := by
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ⟨(hb.pos i).le, hb.le i⟩
    | right i => rw [Fin.append_right]; exact ⟨(hb.pos i).le, hb.le i⟩
  have hu := weighted_cylinder _ _ (price_one_le Δ) hk
    (fun i => (hl i).1) (fun i => (hl i).2) (hb.doubled hΔ hs)
  apply le_of_sq_le_sq _ (pow_nonneg (price_pos _).le _)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, basis_inner hc]
  rw [Fin.prod_univ_add, pow_add] at hu
  simpa only [Fin.append_left, Fin.append_right, sq] using hu


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
