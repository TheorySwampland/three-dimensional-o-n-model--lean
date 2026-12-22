module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Label
import Mathlib.Tactic.Abel

/-!
# Deleting the first departure with many external legs

This is the local counting step for `large-charge/dipole.md` (3). A
reversal changes the sign of two external labels in the difference
orientation. When the moving label itself is reversed, we invert the
whole character before following it. In the absence of a co-located
negative label, neither case increases the number of available departures.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open StatisticalMechanics.PhaseDiagram XY Bridge.Orientation

variable {I : Type}

/-- Move one charge twice, as required by reversal in the difference orientation. -/
def reversePair (p : Charge I) (a b : I) : Charge I :=
  p * (evaluation b / evaluation a)^2

local macro "charge_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

theorem reverse_contact (p : Charge I) (a : I) : reversePair p a a = p := by
  rw [reversePair, div_self', one_pow, mul_one]

theorem reverse_active (p : Charge I) (a b : I) :
    reversePair (evaluation a * p) a b = (evaluation a * (p * evaluation b ^ 2)⁻¹)⁻¹ := by
  unfold reversePair
  charge_eq

theorem reverse_other (p : Charge I) (a b y : I) :
    reversePair (evaluation a * p) y b = evaluation a * reversePair p y b :=
  mul_assoc _ _ _

variable [DecidableEq I] {a b y : I} {p : Charge I} {n : ℤ}

theorem active_at (hp : AtSite a p n) :
    AtSite a (evaluation a * p) (1 + n) := by
  intro z
  change evaluation a (Pi.mulSingle a z) * p (Pi.mulSingle a z) = _
  rw [evaluation_single, hp, show leg a a = 1 by simp [leg], zpow_add]

theorem reverse_active_at (hp : AtSite a p n) (hb : b ≠ a) :
    AtSite a (p * evaluation b ^ 2)⁻¹ (-n) := by
  intro z
  change (p (Pi.mulSingle a z) * (evaluation b ^ 2) (Pi.mulSingle a z))⁻¹ = _
  rw [ContinuousMonoidHom.pow_apply, evaluation_single, leg, ite_eq_right hb,
    zpow_zero, one_pow, mul_one, hp, zpow_neg]

theorem reverse_other_at (hp : AtSite a p n) (hb : b ≠ a) (y : I) :
    AtSite a (reversePair p y b) (n - 2 * leg a y) := by
  have h := AtSite.bond a _ _ (AtSite.bond a _ _ hp b y) b y
  rw [show leg a b = 0 from ite_eq_right hb, show n + 0 - leg a y + 0 - leg a y =
    n - 2 * leg a y by ring] at h
  rw [reversePair, sq, ← mul_assoc]
  exact h

variable [Fintype I]

theorem active_departure (l : List (I × I)) (hp : AtSite a p n) :
    depart a l (fun x w => orient w (evaluation x * p)) =
      (degree a l + (1 + (n : ℝ))) * orient l (evaluation a * p) := by
  have h := departure a _ _ l (active_at hp)
  have he (x : I) : evaluation a * p * (evaluation x / evaluation a) =
      evaluation x * p := by charge_eq
  unfold moved at h
  simpa only [he, Int.cast_add, Int.cast_one] using h.symm

/-- The moving positive leg is the one that was reversed. -/
theorem depart_reverse_active_le (l : List (I × I)) (hp : AtSite a p n)
    (hn : 0 ≤ n) (hb : b ≠ a) :
    depart a l (fun x w => orient w (reversePair (evaluation x * p) x b)) ≤
      (degree a l + (1 + (n : ℝ))) * orient l (reversePair (evaluation a * p) a b) := by
  simp only [reverse_active, orient_inv]
  rw [active_departure l (reverse_active_at hp hb)]
  apply mul_le_mul_of_nonneg_right _ (orient_nonneg l _)
  gcongr
  omega

/-- A different positive leg was reversed. -/
theorem depart_reverse_other_le (l : List (I × I)) (hp : AtSite a p n)
    (hb : b ≠ a) (y : I) :
    depart a l (fun x w => orient w (reversePair (evaluation x * p) y b)) ≤
      (degree a l + (1 + (n : ℝ))) * orient l (reversePair (evaluation a * p) y b) := by
  simp only [reverse_other p _ b y]
  rw [active_departure l (reverse_other_at hp hb y)]
  apply mul_le_mul_of_nonneg_right _ (orient_nonneg l _)
  push_cast
  linarith only [leg_nonneg a y]

/-- Sum over a labelled positive leg from the first cluster and a
labelled negative leg from the other. -/
def exchanged (L R : List I) (p : Charge I) (l : List (I × I)) : ℝ :=
  legSum L fun y => legSum R fun z => orient l (reversePair p y z)

omit [DecidableEq I] in
theorem exchanged_nonneg (L R : List I) (p : Charge I) (l : List (I × I)) :
    0 ≤ exchanged L R p l :=
  legSum_nonneg fun _ _ => legSum_nonneg fun _ _ => orient_nonneg _ _

omit [DecidableEq I] in
theorem exchanged_cons (a : I) (L R : List I) (p : Charge I) (l : List (I × I)) :
    exchanged (a::L) R p l =
      (legSum R fun z => orient l (reversePair p a z)) + exchanged L R p l := rfl

omit [DecidableEq I] in
theorem exchanged_contact (L R : List I) (p : Charge I) (l : List (I × I)) (ha : a ∈ R) :
    orient l p ≤ exchanged (a::L) R p l := by
  rw [exchanged_cons]
  refine le_add_of_le_of_nonneg ?_ (exchanged_nonneg _ _ _ _)
  have h := le_legSum (f := fun z => orient l (reversePair p a z)) ha
    (fun _ _ => orient_nonneg _ _)
  rwa [reverse_contact] at h

theorem depart_exchanged_le (L R : List I) (l : List (I × I))
    (hp : AtSite a p n) (hn : 0 ≤ n) (ha : a ∉ R) :
    depart a l (fun x w => exchanged (x::L) R (evaluation x * p) w) ≤
      (degree a l + (1 + (n : ℝ))) * exchanged (a::L) R (evaluation a * p) l := by
  simp only [exchanged_cons]
  rw [depart_plus, mul_add]
  apply add_le_add
  · rw [depart_sum a l R (fun z x w => orient w (reversePair (evaluation x * p) x z)),
      ← legSum_mul]
    exact legSum_mono fun _ hz => depart_reverse_active_le l hp hn (fun he => ha (he ▸ hz))
  · unfold exchanged
    rw [depart_sum a l L (fun y x w => legSum R fun z =>
      orient w (reversePair (evaluation x * p) y z)), ← legSum_mul]
    apply legSum_mono
    intro y _
    rw [depart_sum a l R (fun z x w => orient w (reversePair (evaluation x * p) y z)),
      ← legSum_mul]
    exact legSum_mono fun _ hz => depart_reverse_other_le l hp (fun he => ha (he ▸ hz)) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
