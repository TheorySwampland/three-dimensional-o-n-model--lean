module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Gram.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cumulant

/-! The two order slots are joined into one matrix. Both copies have the same
support restriction even when a width factor is only reserved on the left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {J V Ω : Type} [DecidableEq J] [Fintype J] [DecidableEq V]
  {d n H : ℝ} {D : Finset V} {X : J → Finset V} {w : J ⊕ J → ℝ}
  {Q : V → Ω → ℝ} {E F : (Ω → ℝ) → ℝ}

/-- The same rectangle restriction on both copies of a table. -/
abbrev twice (X : J → V) : J ⊕ J → V := Sum.elim X X

def restrict (D : Finset V) (X : J → Finset V) (Z : (J → V) → Ω → ℝ)
    (x : J → ↥D) (ω : Ω) : ℝ := clip D X (fun z => Z z ω) x

theorem pair_clip (h₀ : F (fun _ => 0) = 0) (p : ℕ → Prop) [DecidablePred p]
    (x y : J → ↥D) :
    clip D (twice X) (pairMean p E Q F) (Sum.elim x y) =
      gram F (restrict D X (removed p E Q)) x y := by
  have he : (∀ a, ((Sum.elim x y) a).val ∈ (twice X) a) ↔
      (∀ a, (x a).val ∈ X a) ∧ (∀ a, (y a).val ∈ X a) := by
    exact ⟨fun h => ⟨fun a => h (.inl a),fun a => h (.inr a)⟩,fun h a => by
      cases a with
      | inl a => exact h.1 a
      | inr a => exact h.2 a⟩
  simp only [clip,he,gram,restrict,Matrix.of_apply,pairMean,Sum.elim_inl,Sum.elim_inr]
  by_cases h : ∀ a, (x a).val ∈ X a
  · by_cases h' : ∀ a, (y a).val ∈ X a
    · simp [h,h']
    · simp only [h',and_false,ite_false,mul_zero,h₀]
  · simp only [h,false_and,ite_false,zero_mul,h₀]

theorem gram_clip (hd : 2 ≤ d) (p : ℕ → Prop) [DecidablePred p]
    (hF : LinearOn F Q) (h₀ : F (fun _ => 0) = 0) (hX : ∀ i, X i ⊆ D)
    (hw : ∀ i, 0 ≤ w i) (hn : 0 < n) (hc : (Fintype.card (J ⊕ J):ℝ) ≤ n)
    (hm : ∀ A : Finset (J ⊕ J), rect (fun a : ↥A => twice X a.val)
      (fun x => F (removed p E Q x)) ≤ H * ∏ i ∈ A, w i)
    (hk : ∀ A : Finset (J ⊕ J), ¬ Within Sum.isLeft A → p #A →
      Cross d (bend (fun a : ↥A => a.val.isLeft = true)
        (clip D (fun a : ↥A => twice X a.val) (Tensor.joint E Q))) (∏ i ∈ A, w i / n)) :
    Schatten.norm d (gram F (restrict D X (removed p E Q))) ≤
      2^Fintype.card (J ⊕ J) * H * ∏ i, w i := by
  have hx : ∀ i, twice X i ⊆ D := fun i => by cases i <;> exact hX _
  let T := clip D (twice X) (pairMean p E Q F)
  let Y := bend (fun i => i.isLeft = true) T
  have he : gram F (restrict D X (removed p E Q)) =
      (Matrix.of Y).submatrix leftPart rightPart := by
    ext x y
    exact (pair_clip h₀ p x y).symm.trans (bend_elim T x y).symm
  rw [he]
  exact (Schatten.norm_part_le (by linarith) _ leftPart.injective rightPart.injective).trans
    (gram_pair hd p hF hx hw hn hc hm hk)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
