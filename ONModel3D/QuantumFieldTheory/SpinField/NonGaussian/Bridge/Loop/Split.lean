module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Trail

/-! A first departure may be prescribed before the labels are divided,
or equivalently required to belong to one of the two lists afterwards.
No binomial coefficient is lost, including for repeated identical edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop

open Bridge.Orientation

variable {I : Type}
local notation "B" => List (I × I)

theorem split_add (l : B) (f g : B → B → ℝ) :
    split l (fun d r => f d r + g d r) = split l f + split l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons e l ih =>
    rw [split,split,split,← ih]
    congr 1
    funext d r
    ring

theorem split_cons (e : I × I) (l : B) (f : B → B → ℝ) :
    split (e::l) f = split l (fun d r => f (e::d) r) + split l (fun d r => f d (e::r)) := by
  rw [split,split_add]

theorem split_mul (l : B) (c : ℝ) (f : B → B → ℝ) :
    split l (fun d r => c * f d r) = c * split l f := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih =>
    rw [split_cons,split_cons,ih,ih,mul_add]

theorem split_swap (l : B) (f : B → B → ℝ) :
    split l (fun d r => f r d) = split l f := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih =>
    rw [split_cons,split_cons,ih (fun d r => f d (e::r)),ih (fun d r => f (e::d) r),add_comm]

theorem split_nonneg (l : B) {f : B → B → ℝ} (hf : ∀ d r, 0 ≤ f d r) :
    0 ≤ split l f := by
  induction l generalizing f with
  | nil => exact hf _ _
  | cons e l ih =>
    rw [split]
    exact ih fun _ _ => add_nonneg (hf _ _) (hf _ _)

theorem split_left_le (l : B) {f : B → B → ℝ} (hf : ∀ d r, 0 ≤ f d r) :
    f l [] ≤ split l f := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [split_cons]
    exact le_add_of_le_of_nonneg (ih (f := fun d r => f (e::d) r) fun _ _ => hf _ _)
      (split_nonneg _ fun _ _ => hf _ _)

theorem split_left_empty (l : B) {f : B → B → ℝ} (hf : ∀ d r, d ≠ [] → f d r = 0) :
    split l f = f [] l := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih =>
    rw [split,ih]
    · rw [hf _ _ (List.cons_ne_nil _ _),zero_add]
    · intro d r hd
      rw [hf _ _ (List.cons_ne_nil _ _),hf _ _ hd,add_zero]

variable [DecidableEq I]

/-- The two sublists together preserve every internal degree. -/
structure Division (l d r : B) : Prop where
  length : l.length = d.length + r.length
  degree : ∀ v, degreeNat v l = degreeNat v d + degreeNat v r

theorem Division.left {l d r : B} (h : Division l d r) (e : I × I) :
    Division (e::l) (e::d) r := by
  obtain ⟨u,v⟩ := e
  constructor
  · simp only [List.length_cons,h.length]
    omega
  · intro i
    simp only [degreeNat,h.degree i]
    omega

theorem Division.right {l d r : B} (h : Division l d r) (e : I × I) :
    Division (e::l) d (e::r) := by
  obtain ⟨u,v⟩ := e
  constructor
  · simp only [List.length_cons,h.length]
    omega
  · intro i
    simp only [degreeNat,h.degree i]
    omega

theorem split_congr (l : B) {f g : B → B → ℝ}
    (h : ∀ d r, Division l d r → f d r = g d r) :
    split l f = split l g := by
  induction l generalizing f g with
  | nil => exact h [] [] ⟨rfl,fun _ => rfl⟩
  | cons e l ih =>
    rw [split,split]
    exact ih fun d r hd => congrArg₂ (· + ·) (h _ _ (hd.left e)) (h _ _ (hd.right e))

theorem depart_plus (a : I) (l : B) (f g : I → B → ℝ) :
    depart a l (fun x w => f x w + g x w) = depart a l f + depart a l g := by
  induction l generalizing f g with
  | nil => simp [depart]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    simp only [depart,ih]
    ring

theorem depart_mul (a : I) (l : B) (c : ℝ) (f : I → B → ℝ) :
    depart a l (fun x w => c * f x w) = c * depart a l f := by
  induction l generalizing f with
  | nil => simp [depart]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    simp only [depart,ih]
    ring

theorem depart_split_left (a : I) (l : B) (f : I → B → B → ℝ) :
    depart a l (fun x w => split w (f x)) =
      split l (fun d r => depart a d (fun x w => f x w r)) := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    rw [depart,split_cons]
    simp only [split_cons,depart,split_add,split_mul,depart_plus]
    rw [ih (fun x d r => f x ((u,v)::d) r),ih (fun x d r => f x d ((u,v)::r))]
    ring

theorem depart_split_right (a : I) (l : B) (f : I → B → B → ℝ) :
    depart a l (fun x w => split w (f x)) =
      split l (fun d r => depart a r (fun x w => f x d w)) := by
  have h := depart_split_left a l (fun x d r => f x r d)
  refine Eq.trans ?_ (h.trans (split_swap l (fun d r => depart a r (fun x w => f x d w))))
  exact depart_congr a l fun x w _ => (split_swap w (f x)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop
end
