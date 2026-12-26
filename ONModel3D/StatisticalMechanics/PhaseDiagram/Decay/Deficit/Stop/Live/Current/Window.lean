module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Margin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Start.Kernel

/-! Relabel the free slots so that the marked slot is the sole row index.
The current estimate asks only about subsets of the live region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

theorem window_le {C : Type} [Fintype C] [DecidableEq C] {r : ℕ} (a : Fin r)
    (A : (Fin r → V) → ℝ) (U I : Set V) (M : Matrix V C ℝ)
    (f : ({i // i ≠ a} → V) → C) (hf : Function.Injective f)
    (h : ∀ x, (∀ i, x i ∈ U) → A x = M (x a) (f fun i => x i.val)) :
    norm 4 (unfold a (Tensor.restrict a I fun x => if ∀ i, x i ∈ U then A x else 0)) ≤
      norm 4 (Low.keep (fun x _ => x ∈ I) M) := by
  let F := fun x : Fin r → V => M (x a) (f fun i => x i.val)
  have he : Tensor.restrict a I (fun x => if ∀ i, x i ∈ U then A x else 0) =
      fun x => if ∀ i, x i ∈ U then Tensor.restrict a I A x else 0 := by
    funext x
    simp only [Tensor.restrict]
    split_ifs <;> rfl
  rw [he]
  refine (norm_window a (F := Tensor.restrict a I F) (fun x hx => ?_)).trans
    ((Schatten.norm_rows_le _ _).trans ?_)
  · simp only [Tensor.restrict,h x hx,F]
  · refine le_trans (le_of_eq ?_) (Schatten.norm_part_le (by norm_num : (1:ℝ) < 4)
      (Low.keep (fun x _ => x ∈ I) M) Function.injective_id hf)
    refine congrArg (norm 4) (Matrix.ext fun x y => ?_)
    simp only [unfold,Tensor.slot,Tensor.restrict,Low.keep,Matrix.of_apply,
      Matrix.submatrix_apply,id,F,↓reduceDIte]
    have h₁ : (fun i : {i // i ≠ a} =>
        if h : i.val = a then x else y ⟨i.val,h⟩) = y := by
      funext i
      exact dite_eq_right i.property
    rw [h₁]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
  {T : Walk μ K} {Q : V → Ω → ℝ} {k : ℕ} {ξ : Record K}

theorem window_two (a : Fin 2) (U I : Set V) (M : Matrix V V ℝ)
    (h : ∀ x ∈ U, ∀ y ∈ U, Low.cumulantAt T Q k ξ ![x,y] = M x y) :
    norm 4 (unfold a (Tensor.restrict a I fun x => if ∀ i, x i ∈ U then
      Low.cumulantAt T Q k ξ x else 0)) ≤ norm 4 (Low.keep (fun x _ => x ∈ I) M) := by
  let e := Equiv.swap (0 : Fin 2) a
  have h₀ : e 0 = a := Equiv.swap_apply_left _ _
  let b : {i // i ≠ a} := ⟨e 1,fun he => by have := e.injective (he.trans h₀.symm); contradiction⟩
  refine window_le a _ _ _ M (fun y => y b) ?_ ?_
  · intro y z he
    funext i
    obtain ⟨j,hj⟩ := e.surjective i.val
    fin_cases j
    · exact False.elim (i.property (hj.symm.trans h₀))
    · exact congrArg (fun t => y t) (Subtype.ext hj.symm) |>.trans
        (he.trans (congrArg (fun t => z t) (Subtype.ext hj)))
  · intro x hx
    refine Eq.trans ?_ (h _ (hx a) _ (hx b.val))
    exact (Low.cumulantAt_equiv T Q k ξ e (x := x) (x' := ![x a,x b.val]) fun i => by
      fin_cases i
      · exact congrArg x h₀
      · rfl).symm

theorem window_three (a : Fin 3) (U I : Set V) (M : Matrix V (V × V) ℝ)
    (h : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Low.cumulantAt T Q k ξ ![x,y,z] = M x (y,z)) :
    norm 4 (unfold a (Tensor.restrict a I fun x => if ∀ i, x i ∈ U then
      Low.cumulantAt T Q k ξ x else 0)) ≤ norm 4 (Low.keep (fun x _ => x ∈ I) M) := by
  let e := Equiv.swap (0 : Fin 3) a
  have h₀ : e 0 = a := Equiv.swap_apply_left _ _
  let b : {i // i ≠ a} := ⟨e 1,fun he => by have := e.injective (he.trans h₀.symm); contradiction⟩
  let c : {i // i ≠ a} := ⟨e 2,fun he => by have := e.injective (he.trans h₀.symm); contradiction⟩
  refine window_le a _ _ _ M (fun y => (y b,y c)) ?_ ?_
  · intro y z he
    have hb : y b = z b := congrArg Prod.fst he
    have hc : y c = z c := congrArg Prod.snd he
    funext i
    obtain ⟨j,hj⟩ := e.surjective i.val
    fin_cases j
    · exact False.elim (i.property (hj.symm.trans h₀))
    · rwa [show i = b from Subtype.ext hj.symm]
    · rwa [show i = c from Subtype.ext hj.symm]
  · intro x hx
    refine Eq.trans ?_ (h _ (hx a) _ (hx b.val) _ (hx c.val))
    exact (Low.cumulantAt_equiv T Q k ξ e (x := x) (x' := ![x a,x b.val,x c.val]) fun i => by
      fin_cases i
      · exact congrArg x h₀
      · rfl
      · rfl).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
