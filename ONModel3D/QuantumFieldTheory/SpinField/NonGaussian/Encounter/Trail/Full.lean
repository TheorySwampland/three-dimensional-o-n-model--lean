module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Slot

/-! Sum all matchings of the positive and negative external labels.
The factorials remain present until the marked paths have been cut.
The contact summand counts each coincident negative label separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge Bridge.Orientation Bridge.Loop Bridge.Arm
open Dipole.Label (cut cut_cons cut_congr)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

omit [DecidableEq I] in
theorem cut_mul (N : List I) (c : ℝ) (F : I → List I → ℝ) :
    cut N (fun y Q => c * F y Q) = c * cut N F := by
  induction N generalizing F with
  | nil => simp
  | cons a N ih => simp only [cut_cons, ih, mul_add]

private theorem cut_leg (N : List I) (a : I) (t : ℝ) :
    cut N (fun b _ => (leg a b : ℝ) * t) = (multiplicity a N : ℝ) * t := by
  induction N with
  | nil => simp
  | cons b N ih => rw [cut_cons,ih,multiplicity_cons,Int.cast_add,add_mul]

variable [Fintype I]

def full (P N : List I) (l : B) : ℝ :=
  slots l (P++N) * orient l (labels P / labels N)

theorem full_nonneg (P N : List I) : 0 ≤ full P N :=
  fun _ => mul_nonneg (slots_positive _ _).le (orient_nonneg _ _)

@[simp] theorem full_nil (l : B) : full [] [] l = vac l := by simp [full,vac]

theorem full_perm {P P' N N' : List I} (hp : P.Perm P') (hn : N.Perm N') :
    full P N = full P' N' := by
  have h₁ : labels P = labels P' := (hp.map evaluation).prod_eq
  have h₂ : labels N = labels N' := (hn.map evaluation).prod_eq
  funext l
  rw [full,full,slots_perm l (hp.append hn),h₁,h₂]

theorem full_flip (P N : List I) : full P N = full N P := by
  funext l
  rw [full,full,slots_perm l List.perm_append_comm,← orient_inv,inv_div]

private theorem contact_total (a : I) (P N : List I) (l : B) :
    (incidence l ((a::P)++N) a : ℝ) *
      cut N (fun b Q => (leg a b : ℝ) * full P Q l) =
    (multiplicity a N : ℝ) * (2 * full (a::P) N l) := by
  rw [← cut_mul, ← cut_leg]
  apply cut_congr
  intro b Q hp
  by_cases hb : b = a
  · subst b
    have he : incidence l ((a::P)++N) a = incidence l ((a::P)++(a::Q)) a := by
      simp only [incidence, List.count_append, hp.count_eq]
    rw [he,full_perm (.refl _) hp, full,full,slots_pair,labels_cons,labels_cons,
      mul_div_mul_left_eq_div]
    ring
  · simp [leg,hb]

omit [Fintype I] in
theorem label_difference (a : I) (P N : List I) :
    AtSite a (labels P / labels N) (multiplicity a P - multiplicity a N) := by
  intro z
  change labels P _ / labels N _ = _
  rw [labels_at,labels_at,zpow_sub,div_eq_mul_inv]

private theorem open_total (a : I) (P N : List I) (l : B) :
    (incidence l ((a::P)++N) a : ℝ) *
      (2⁻¹ * depart a l (fun x w => full (x::P) N w)) =
      (degree a l + (1 + (multiplicity a P : ℝ) - multiplicity a N)) *
        full (a::P) N l := by
  have hd := active_departure l (label_difference a P N)
  rw [Int.cast_sub,← add_sub_assoc] at hd
  rw [full, labels_cons, mul_div_assoc, mul_left_comm _ (slots _ _),← hd]
  rw [← mul_assoc,← depart_mul,← depart_mul]
  apply depart_congr_del
  intro x w _ hw
  rw [full,labels_cons,mul_div_assoc,slots_depart hw]
  ring

theorem full_step (a : I) (P N : List I) (l : B) :
    full (a::P) N l = cut N (fun b Q => (leg a b : ℝ) * full P Q l) +
      2⁻¹ * depart a l (fun x w => full (x::P) N w) := by
  apply mul_left_cancel₀ (incidence_pos l a P N).ne'
  rw [mul_add,contact_total,open_total,incidence_cons]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
end
