module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Bond
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Feature
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Taylor

/-! The last-layer bond features have finite coordinate expansions
with a uniform coefficient cost per open leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix Finset Heat.Board
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

/-- The product of the one-leg expansions preserves the coordinate and
Euclidean bounds and pays one uniform factor for each leg. -/
theorem legs : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (X : Type) [Fintype X],
    ∃ (L : Type) (_ : Fintype L) (a : L → ℝ) (u v : L → (X → Angular.Bits n) → ℝ),
      (∀ l, 0 ≤ a l) ∧ (∑ l, a l) ≤ C^(Fintype.card X) ∧ (∀ l i, |u l i| ≤ 1) ∧
      (∀ l, ∑ j, (v l j)^2 ≤ 1) ∧
      Matrix.of (Layer.legs n (X := X)) = ∑ l, a l • vecMulVec (u l) (v l) := by
  classical
  obtain ⟨C,hC⟩ := taylor
  refine ⟨max 1 (C+1),le_max_left _ _,?_⟩
  intro n X _
  obtain ⟨c,f,hc,hsum,hf,hgram⟩ := hC n
  obtain ⟨L,inst,a,u,v,ha,hs,hu,hv,he⟩ := feature (Layer.gram n) c f (by
    simpa only [Matrix.smul_apply,smul_eq_mul,vecMulVec_apply] using hgram) hf hc hsum
  let _ : Fintype L := inst
  let a' (l : X → L) : ℝ := ∏ p, a (l p)
  let u' (l : X → L) (i : X → Angular.Bits n) : ℝ := ∏ p, u (l p) (i p)
  let v' (l : X → L) (j : X → Angular.Bits n) : ℝ := ∏ p, v (l p) (j p)
  refine ⟨X → L,inferInstance,a',u',v',?_,?_,?_,?_,?_⟩
  · exact fun l => prod_nonneg fun p _ => ha (l p)
  · change (∑ l : X → L, ∏ p, a (l p)) ≤ _
    rw [← Fintype.prod_sum (fun (_ : X) k => a k),prod_const,card_univ]
    exact pow_le_pow_left₀ (sum_nonneg fun k _ => ha k) (hs.trans (le_max_right _ _)) _
  · intro l i
    change |∏ p, u (l p) (i p)| ≤ 1
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => hu (l p) (i p)
  · intro l
    change (∑ j : X → Angular.Bits n, (∏ p, v (l p) (j p))^2) ≤ 1
    simp only [← Finset.prod_pow,← Fintype.prod_sum (fun p k => (v (l p) k)^2)]
    exact prod_le_one₀ (fun p _ => sum_nonneg fun k _ => sq_nonneg (v (l p) k))
      fun p _ => hv (l p)
  · have hentry (i j : Angular.Bits n) : Layer.gram n i j = ∑ k, a k * (u k i * v k j) := by
      simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply] using
        congrArg (fun A : Matrix (Angular.Bits n) (Angular.Bits n) ℝ => A i j) he
    ext i j
    simp only [Layer.legs,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      vecMulVec_apply,hentry,Fintype.prod_sum,a',u',v',Finset.prod_mul_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
