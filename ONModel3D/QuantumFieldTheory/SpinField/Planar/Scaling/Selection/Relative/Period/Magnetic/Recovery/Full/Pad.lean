module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Fusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Constant

/-! Insert constant vacuum slots by grouping each input into a singleton or an empty fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Pad

open UniqueCFT.Rigidity.Arc (Jet)
open Local (multiply)
open scoped Classical

variable {X Y : Type} {k t n : ℕ} (p : Fin t → Fin k)

def count (i : Fin k) : ℕ := if ∃ j, p j = i then 1 else 0

def index (i : Fin k) (hi : ∃ j, p j = i) : Fin (count p i) :=
  ⟨0,by simp [count,hi]⟩

theorem used (i : Fin k) (j : Fin (count p i)) : ∃ l, p l = i := by
  by_contra h
  have he := j.isLt
  simp [count,h] at he

theorem unique (i : Fin k) (a b : Fin (count p i)) : a = b := by
  have h : count p i = 1 := ite_eq_left (used p i a)
  have ha := a.isLt
  have hb := b.isLt
  exact Fin.ext (by omega)

def gather (z : X) (i : Fin k) (x : Fin (count p i) → X) : X :=
  if h : ∃ j, p j = i then x (index p i h) else z

variable {p} (h : Function.Injective p)

def equiv (h : Function.Injective p) : (Σ i, Fin (count p i)) ≃ Fin t where
  toFun v := (used p v.1 v.2).choose
  invFun j := ⟨p j,index p (p j) ⟨j,rfl⟩⟩
  left_inv v := by
    refine Sigma.ext (used p v.1 v.2).choose_spec ?_
    have hu : ∀ i l, i = l → ∀ (a : Fin (count p i)) (b : Fin (count p l)), HEq a b := by
      rintro i l rfl a b
      exact heq_of_eq (unique p i a b)
    exact hu _ _ (used p v.1 v.2).choose_spec _ _
  right_inv j := h (used p (p j) (index p (p j) ⟨j,rfl⟩)).choose_spec

theorem gather_eq (z : X) (y : Fin t → X) :
    (fun i => gather p z i (fun j => y (equiv h ⟨i,j⟩))) =
      Function.extend p y (fun _ => z) := by
  funext i
  by_cases hi : ∃ j, p j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [h.extend_apply,gather,dite_eq_left (show ∃ l, p l = p j from ⟨j,rfl⟩)]
    exact congrArg y ((equiv h).apply_symm_apply j)
  rw [Function.extend_apply' _ _ _ hi,gather,dite_eq_right hi]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem one {m : ℕ} (e : m = 1) (l : Fin m) (U : Fin m → Values n X) :
    multiply n (fun y => y l) U = U l := by
  subst m
  rw [show U = (fun _ => U l) from funext fun _ => congrArg U (Subsingleton.elim _ _)]
  rw [Subsingleton.elim l 0]
  exact Seed.multiply_one _

theorem zero {m : ℕ} (e : m = 0) (z : X) (U : Fin m → Values n X) :
    multiply n (fun _ => z) U = Power.pure 1 z := by
  subst m
  funext l
  simp [multiply,Local.factor,Power.pure]

theorem gather_jet (z : X) (y : Fin t → Values n X) :
    (fun i => multiply n (gather p z i) (fun j => y (equiv h ⟨i,j⟩))) =
      Function.extend p y (fun _ => Power.pure 1 z) := by
  funext i
  by_cases hi : ∃ j, p j = i
  · obtain ⟨j,rfl⟩ := hi
    have hh : ∃ l, p l = p j := ⟨j,rfl⟩
    have he : gather p z (p j) = fun x => x (index p _ hh) := by
      funext x; rw [gather,dite_eq_left hh]
    rw [h.extend_apply,he,one (show count p (p j) = 1 from ite_eq_left hh)]
    exact congrArg y ((equiv h).apply_symm_apply j)
  have he : gather p z i = fun _ => z := by funext x; rw [gather,dite_eq_right hi]
  rw [Function.extend_apply' _ _ _ hi,he,zero (show count p i = 0 from ite_eq_right hi)]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

include h in
theorem pad (z : X) (y : Fin t → Values n X)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y)
    (g : (Fin t → X) → Y) (T : Values n (Y →L[ℝ] ℝ))
    (he : ∀ w, testAt T (f (Function.extend p w (fun _ => z))) = testAt T (g w)) :
    pair T (multiply n f (Function.extend p y (fun _ => Power.pure 1 z))) =
      pair T (multiply n g y) := by
  rw [← gather_jet h]
  refine Seed.fusion (equiv h) f (gather p z) g T T y fun w => ?_
  rw [gather_eq]
  exact he w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Pad
end
