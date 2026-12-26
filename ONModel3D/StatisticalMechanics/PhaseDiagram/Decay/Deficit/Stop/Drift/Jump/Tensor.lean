module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Operator

/-! The column gain on old slots at one observation. The Gram matrix of a split
is a sum over the new tuple, with the old synthesis restricted to its neighboring window.
See onset/jump.md, the estimate following (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

private theorem eight_sq {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    (Y : Matrix R C ℝ) : norm 8 Y ^ 2 = norm 4 (Yᵀ * Y) := by
  rw [norm_transpose_mul_self (by norm_num)]
  norm_num

theorem norm_tensor {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X]
    [Fintype Y] [DecidableEq Y] (K : Matrix Unit A ℝ) (G : A → Matrix X Y ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hG : ∀ a, norm 8 (G a) ≤ η) :
    norm 8 (Matrix.of fun (p : Unit × A × X) (y : Y) =>
      K p.1 p.2.1 * G p.2.1 p.2.2 y) ≤ norm 2 K * η := by
  let N := Matrix.of fun (p : Unit × A × X) (y : Y) => K p.1 p.2.1 * G p.2.1 p.2.2 y
  have he : Nᵀ * N = ∑ a, K () a^2 • ((G a)ᵀ * G a) := by
    ext x y
    simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,
      Fintype.sum_prod_type,Fintype.sum_unique,N,of_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  change norm 8 N ≤ _
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _ _) hη) ?_
  rw [eight_sq,he,mul_pow,norm_two_sq]
  simp only [Fintype.sum_unique,sum_mul]
  refine (Schatten.norm_sum_le (by norm_num) _ _).trans (sum_le_sum fun a _ => ?_)
  rw [Schatten.norm_smul (by norm_num),abs_of_nonneg (sq_nonneg _),← eight_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _ _) (hG a) _) (sq_nonneg _)

/-- Window gain on the old synthesis. -/
def EightOn {V C : Type} [Fintype V] [Fintype C] [DecidableEq C] {n : ℕ}
    (Λ : Scale V) (r₀ m : ℕ) (Y : Matrix (Old V n) C ℝ) (h e : ℝ) : Prop :=
  norm 8 Y ≤ h ∧ ∀ i < m, ∀ s t, Active Λ (width Λ (r₀*2^i)) t →
    norm 8 (rowPart (oldLabel Λ (width Λ (r₀*2^i)) s) t Y) ≤ h * decay r₀ i e

/-- Gain provided by the unmarked old synthesis when the low factor carries the mark. -/
theorem same_eight {A : ℝ} (hA : 1 ≤ A) (b : ℕ) [NeZero b] : ∃ D, 0 < D ∧
    ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      {Λ : Scale V} {n r₀ m : ℕ}, Λ.A = A → Ranks Λ b n r₀ m →
      ∀ (P : ∀ k, Pick b k → Prop) [∀ k, DecidablePred (P k)] {K : Matrix Unit (Fin b → V) ℝ}
        {Y : Matrix (Old V n) C ℝ} {α η : ℝ}, norm 2 K ≤ α → 0 ≤ η →
          Level (fun _ : Unit => Y) → EightOn Λ r₀ m Y η (((b:ℝ)+3)/2) →
          norm 8 (observed (insertion Λ P (sameTable K fun _ => Y))) ≤
            D * ((Λ.v^b)⁻¹ * √((r₀:ℝ)^b) * (α * η)) := by
  obtain ⟨D,hD,h⟩ := insertion_total hA b
  refine ⟨D,hD,fun {V C} _ _ _ _ {Λ n r₀ m} hΛ hr P _ {K Y α η} hK hη hs hg => ?_⟩
  have hα := (norm_nonneg 2 _).trans hK
  refine h Λ (schattenCosting Unit C (p := 8) (by norm_num)) hΛ hr.height_pos hr.first hr.double hr.last
    P (M := sameTable K fun _ => Y) (fun k x y c i => ?_) (mul_nonneg hα hη) ?_ fun i hi a s δ => ?_
  · exact congrArg (_ * ·) (hs i.1 k y c i.2)
  · change norm 8 _ ≤ _
    rw [observed_same,norm_rows]
    exact (norm_tensor K (fun _ => Y) hη fun _ => hg.1).trans (mul_le_mul_of_nonneg_right hK hη)
  · change norm 8 _ ≤ _
    rw [norm_same,mul_assoc α]
    have hd := mul_nonneg hη (decay_nonneg r₀ i (((b:ℝ)+3)/2))
    exact (norm_tensor K (fun x => rowPart (oldLabel Λ (width Λ (r₀*2^i)) s)
      (newLabel Λ (width Λ (r₀*2^i)) a δ x) Y) hd fun x =>
      hg.2 i hi s _ (new_active Λ _ a δ x)).trans (mul_le_mul_of_nonneg_right hK hd)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
