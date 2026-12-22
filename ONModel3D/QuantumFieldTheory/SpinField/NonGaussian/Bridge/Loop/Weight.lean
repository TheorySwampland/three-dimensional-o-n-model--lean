module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Hit

/-! Counts with the pairing factorials restored. Pairing a labelled
incoming end to a bond then deletes its first copy with coefficient
one half. In the vacuum, distinguishing the first departure at a given
site turns the rest of that cycle into an open trail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop

open Bridge.Orientation StatisticalMechanics.PhaseDiagram XY

variable {I : Type} [DecidableEq I]
local notation "B" => List (I × I)

theorem depart_empty {a : I} {l : B} (h : degreeNat a l = 0) (f : I → B → ℝ) :
    depart a l f = 0 := by
  rw [← depart_zero a l]
  apply depart_congr_del
  intro x w _ hd
  have he := hd a
  rw [ite_eq_left rfl,h] at he
  omega

theorem degreeNat_eq_zero {a : I} {l : B} (h : degree a l = 0) : degreeNat a l = 0 := by
  exact_mod_cast (degreeNat_cast a l).trans h

theorem degree_eq_zero {a : I} {l : B} (h : degreeNat a l = 0) : degree a l = 0 := by
  rw [← degreeNat_cast,h,Nat.cast_zero]

variable [Fintype I]

def vac (l : B) : ℝ := slots l [] * orient l 1

theorem vac_nonneg (l : B) : 0 ≤ vac l :=
  mul_nonneg (slots_positive _ _).le (orient_nonneg _ _)

theorem vac_nil : vac ([] : B) = 1 := by
  classical
  rw [vac,orient_nil]
  simp [slots,incidence,degreeNat,halfFact]

def marked (l : B) (a b : I) (f : List I → ℝ) : ℝ :=
  slots l [a,b] * trail l a b f

theorem marked_step (l : B) (a b : I) (f : List I → ℝ) :
    marked l a b f = (leg a b : ℝ) * vac l * f [a] +
      2⁻¹ * depart a l (fun x w => marked w x b (fun t => f (a::t))) := by
  have ht : slots l [a,b] * (2 * leg a b * orient l 1 * f [a]) =
      (degree a l + 1 + leg a b) * ((leg a b : ℝ) * vac l * f [a]) := by
    by_cases hb : b = a
    · subst b
      rw [slots_stop,vac]
      ring
    · simp [leg,hb]
  apply mul_left_cancel₀ (slots_pos l a b).ne'
  rw [marked,mul_left_comm _ (slots l [a,b]),trail_step,mul_add,ht,
    mul_add (degree a l + 1 + leg a b),← mul_assoc (degree a l + 1 + leg a b) 2⁻¹]
  congr 1
  rw [← depart_mul,← depart_mul]
  apply depart_congr_del
  intro x w _ hd
  rw [slots_move hd,marked]
  ring

theorem vac_step (l : B) (y : I) :
    degree y l * vac l = depart y l (fun x w => marked w x y (fun _ => 1)) := by
  have hp : AtSite y 1 0 := fun z => by rw [zpow_zero]; rfl
  have he := departure y 1 0 l hp
  simp only [Int.cast_zero,add_zero] at he
  rw [vac,mul_left_comm,he,← depart_mul]
  apply depart_congr_del
  intro x w _ hd
  rw [marked,trail_total,slots_start hd,moved,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop
end
