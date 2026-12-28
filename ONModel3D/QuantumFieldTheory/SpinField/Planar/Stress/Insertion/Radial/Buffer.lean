module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Domain

/-! # A bounded single magnetic insertion on a radial annulus -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z₀ : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
  {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Buffer (inserted price price_pos annulus_bound)

/-- The centered dilation multiplier depends on the word length.
With that multiplier inside the sum, words of every length can be
combined with the same annular bound. -/
theorem buffered_insert_weighted (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point 2, 1/8 ≤ radius z → radius z ≤ 1/2 →
      ∀ (i : Fin 2) (ι : Type) [Fintype ι] (w : ι → Word) (c : ι → ℝ),
        ‖∑ j, c j • (energy Δ (w j).length (1/16) •
          state G Δ (Fin.cons i (w j).label) (Fin.cons z ((1/16:ℝ) • (w j).point)))‖ ≤
            C * ‖∑ j, c j • vector G Δ (w j)‖ :=
  ⟨price Δ / (1/8:ℝ)^Δ, div_pos (price_pos Δ) (by positivity),
    fun _ h₁ h₂ i _ _ w c => annulus_bound hν hS h hG hc h₁ h₂ i w c⟩

/-- For a fixed magnetic degree its multiplier may instead be
absorbed into the constant. -/
theorem buffered_insert_length (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point 2, 1/8 ≤ radius z → radius z ≤ 1/2 →
      ∀ (i : Fin 2) (ι : Type) [Fintype ι] (w : ι → Word) (c : ι → ℝ),
        (∀ j, (w j).length = n) →
        ‖∑ j, c j • state G Δ (Fin.cons i (w j).label)
          (Fin.cons z ((1/16:ℝ) • (w j).point))‖ ≤ C * ‖∑ j, c j • vector G Δ (w j)‖ := by
  obtain ⟨C, hC, hb⟩ := buffered_insert_weighted hν hS h hG hc
  have he := energy_pos Δ n (by norm_num : (0:ℝ) < 1/16)
  refine ⟨C / energy Δ n (1/16), div_pos hC he, fun z h₁ h₂ i ι _ w c hw => ?_⟩
  have hu := hb z h₁ h₂ i ι w c
  simp only [hw, smul_comm (c _) (energy Δ n (1/16)), ← Finset.smul_sum,
    norm_smul, Real.norm_eq_abs, abs_of_pos he] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ he, mul_comm]
  exact hu

/-- The degree-two specialization used by the anisotropic face packet. -/
theorem buffered_insert (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point 2, 1/8 ≤ radius z → radius z ≤ 1/2 →
      ∀ (i : Fin 2) (ι : Type) [Fintype ι] (w : ι → Word) (c : ι → ℝ),
        (∀ j, (w j).length = 2) →
        ‖∑ j, c j • state G Δ (Fin.cons i (w j).label)
          (Fin.cons z ((1/16:ℝ) • (w j).point))‖ ≤ C * ‖∑ j, c j • vector G Δ (w j)‖ :=
  buffered_insert_length hν hS h hG hc 2

/-- The arbitrary-degree action descends through the null space and
extends to a bounded linear map on the completed radial Hilbert space. -/
theorem buffered_operator (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Point 2, 1/8 ≤ radius z → radius z ≤ 1/2 →
      ∀ i : Fin 2, ∃ T : Space G Δ →L[ℝ] Space G Δ, ‖T‖ ≤ C ∧
        ∀ a : Word, T (vector G Δ a) = inserted G Δ z i a := by
  obtain ⟨C, hC, hb⟩ := buffered_insert_weighted hν hS h hG hc
  refine ⟨C, hC, fun z h₁ h₂ i => ?_⟩
  let A := lin (inserted G Δ z i)
  have ha (p : Raw) : ‖A p‖ ≤ C * ‖lift G Δ p‖ := by
    unfold A
    rw [← lin_vector, lin_combine, lin_combine]
    exact hb z h₁ h₂ i _ _ _
  have ht : Controlled G Δ A := ⟨C, ha⟩
  refine ⟨extend A, (extend A).opNorm_le_bound hC.le ?_, fun a => ?_⟩
  · intro x
    refine (dense_lift G Δ).induction_on (p := fun y => ‖extend A y‖ ≤ C * ‖y‖)
      x (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro p
    rw [ht.eq]
    exact ha p
  · rw [← lift_raw, ht.eq]
    exact lin_raw _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial
end
