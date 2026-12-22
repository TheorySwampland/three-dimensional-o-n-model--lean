module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Linear

/-!
# Lists of labelled unit charges

Repeated entries stand for distinct external legs. In the cross-cluster
bound of `xy-threshold/separation.md` (5) the two sums run over labels,
including coincident ones. The sum commutes with deletion of a marked
bond and with the final sum over bond lists.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open StatisticalMechanics.PhaseDiagram XY Bridge.Orientation Bridge.Switch

variable {I : Type}

/-- Product of all positive unit charges in a list. -/
def labels (L : List I) : Charge I := (L.map evaluation).prod

@[simp] theorem labels_nil : labels ([] : List I) = 1 := rfl

@[simp] theorem labels_cons (a : I) (L : List I) :
    labels (a :: L) = evaluation a * labels L := rfl

theorem remove_label (a : I) {L : List I} (h : a ∈ L) :
    ∃ R : List I, R.length + 1 = L.length ∧ labels L = evaluation a * labels R := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · exact ⟨L,rfl,rfl⟩
    obtain ⟨R,hr,he⟩ := ih ha
    refine ⟨b :: R, congrArg Nat.succ hr, ?_⟩
    rw [labels_cons, he, labels_cons, mul_left_comm]

/-- Each occurrence of a label contributes its own summand. -/
def legSum (L : List I) (f : I → ℝ) : ℝ := (L.map f).sum

@[simp] theorem legSum_nil (f : I → ℝ) : legSum [] f = 0 := rfl

@[simp] theorem legSum_cons (a : I) (L : List I) (f : I → ℝ) :
    legSum (a :: L) f = f a + legSum L f := rfl

theorem legSum_congr {f g : I → ℝ} {L : List I} (h : ∀ i ∈ L, f i = g i) :
    legSum L f = legSum L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [legSum_cons, legSum_cons, h a (by simp), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem legSum_mono {f g : I → ℝ} {L : List I} (h : ∀ i ∈ L, f i ≤ g i) :
    legSum L f ≤ legSum L g := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    exact add_le_add (h a (by simp)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem legSum_nonneg {f : I → ℝ} {L : List I} (h : ∀ i ∈ L, 0 ≤ f i) :
    0 ≤ legSum L f := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    exact add_nonneg (h a (by simp)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem le_legSum {f : I → ℝ} {L : List I} {b : I} (h : b ∈ L)
    (hf : ∀ i ∈ L, 0 ≤ f i) : f b ≤ legSum L f := by
  induction L with
  | nil => simp at h
  | cons c L ih =>
    have ht := fun i (hi : i ∈ L) => hf i (List.mem_cons_of_mem _ hi)
    rcases List.mem_cons.mp h with rfl | hb
    · exact le_add_of_nonneg_right (legSum_nonneg ht)
    · exact (ih hb ht).trans (le_add_of_nonneg_left (hf c (by simp)))

theorem legSum_add (L : List I) (f g : I → ℝ) :
    legSum L (fun i => f i + g i) = legSum L f + legSum L g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [legSum_cons, ih]
    ac_rfl

theorem legSum_mul (L : List I) (c : ℝ) (f : I → ℝ) :
    legSum L (fun i => c * f i) = c * legSum L f := by
  induction L with
  | nil => simp
  | cons a L ih => rw [legSum_cons, legSum_cons, ih, mul_add]

theorem legSum_const (L : List I) (c : ℝ) :
    legSum L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih => rw [legSum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem mass_legSum {E B : Type} [Fintype I] [Fintype E]
    {g : Graph I E} {J : E → ℝ} (L : List B)
    {F : B → List (I × I) → ℝ} {z : B → ℝ} (h : ∀ b ∈ L, Mass g J (F b) (z b)) :
    Mass g J (fun l => legSum L (fun b => F b l)) (legSum L z) := by
  induction L with
  | nil => exact Mass.zero _ _
  | cons b L ih =>
    exact (h b (by simp)).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

variable [DecidableEq I]

def multiplicity (a : I) (L : List I) : ℤ := (L.map (leg a)).sum

@[simp] theorem multiplicity_nil (a : I) : multiplicity a [] = 0 := rfl

@[simp] theorem multiplicity_cons (a b : I) (L : List I) :
    multiplicity a (b :: L) = leg a b + multiplicity a L := rfl

theorem multiplicity_nonneg (a : I) (L : List I) : 0 ≤ (multiplicity a L : ℝ) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [multiplicity_cons, Int.cast_add]
    exact add_nonneg (leg_nonneg _ _) ih

theorem multiplicity_zero {a : I} {L : List I} (h : a ∉ L) : multiplicity a L = 0 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.mem_cons, not_or] at h
    rw [multiplicity_cons, ih h.2, leg, ite_eq_right (Ne.symm h.1), add_zero]

theorem labels_at (a : I) (L : List I) :
    AtSite a (labels L) (multiplicity a L) := by
  intro z
  induction L with
  | nil => simp
  | cons b L ih =>
    change evaluation b (Pi.mulSingle a z) * labels L (Pi.mulSingle a z) = _
    rw [ih, evaluation_single, multiplicity_cons, zpow_add]

theorem depart_sum {B : Type} (a : I) (l : List (I × I)) (L : List B)
    (F : B → I → List (I × I) → ℝ) :
    depart a l (fun x w => legSum L (fun b => F b x w)) =
      legSum L (fun b => depart a l (F b)) := by
  induction l generalizing F with
  | nil => rw [depart]; simp [depart, legSum_const]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    simp only [depart]
    rw [ih (fun b x w => F b x ((u,v)::w)), legSum_add, legSum_add, legSum_mul, legSum_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
