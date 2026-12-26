module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Visit
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantRead

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance.Chance

/-! The order, coin probabilities and cutoffs of the successive scans in center/sequence.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate

abbrev Tape (T : Type) (R : ℕ) := Fin R → T → Bool
abbrev Slot (T : Type) (R : ℕ) [Fintype T] := Fin R ×ₗ Fin (Fintype.card T)

structure Plan (T : Type) (R : ℕ) [Fintype T] where
  order : Fin (Fintype.card T) ≃ T
  p : Fin R → ℝ
  lower : Fin R → ℝ
  byTwo : Fin R → Bool

variable {T : Type} {R : ℕ} [Fintype T]

def stage (i : Slot T R) : Fin R := (ofLex i).1

def Plan.site (P : Plan T R) (i : Slot T R) : T := P.order (ofLex i).2

def Plan.atSite (P : Plan T R) (j : Fin R) (x : T) : Slot T R := toLex (j, P.order.symm x)

@[simp] theorem stage_atSite (P : Plan T R) (j : Fin R) (x : T) :
    stage (P.atSite j x) = j := rfl

@[simp] theorem Plan.site_atSite (P : Plan T R) (j : Fin R) (x : T) :
    P.site (P.atSite j x) = x := P.order.apply_symm_apply x

@[simp] theorem Plan.atSite_site (P : Plan T R) (i : Slot T R) :
    P.atSite (stage i) (P.site i) = i := by
  simp [atSite, stage, site]

def pathMass (p : Fin R → ℝ) (ω : Tape T R) := ∏ j, coin (p j) (ω j)

theorem pathMass_nonneg {p : Fin R → ℝ} (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (ω : Tape T R) :
    0 ≤ pathMass p ω :=
  Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun _ _ => by
    split
    exacts [hp j, sub_nonneg.mpr (hp' j)]

theorem sum_pathMass [DecidableEq T] (p : Fin R → ℝ) : ∑ ω : Tape T R, pathMass p ω = 1 := by
  simp only [pathMass, ← Fintype.prod_sum]
  simp [Variance.sum_coin]

def Plan.Valid (P : Plan T R) : Prop :=
  (∀ j, 0 < P.p j) ∧ (∀ j, P.p j ≤ 1) ∧ ∀ j, 0 < P.lower j

def Plan.bit (P : Plan T R) (ω : Tape T R) (i : Slot T R) := ω (stage i) (P.site i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
