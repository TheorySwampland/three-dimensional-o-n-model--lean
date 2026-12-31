module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic
public import Mathlib.Data.Quot

/-! Label every flag component by one of its sites. Keeping the original
site type for the labels permits averaging over the same space of signs
for every set of open bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component

open ShortArm.Flag

variable {Λ : Finset Site} {D : Finset Bond} {x y : ↥Λ}

def relation (Λ : Finset Site) (D : Finset Bond) : Setoid ↥Λ where
  r x y := conn D x.val y.val
  iseqv := ⟨fun _ => conn_refl _ _,fun h => conn_symm h,fun h g => conn_trans h g⟩

def rep (D : Finset Bond) (x : ↥Λ) : ↥Λ :=
  Quotient.out (Quotient.mk (relation Λ D) x)

theorem rep_conn (D : Finset Bond) (x : ↥Λ) : conn D x.val (rep D x).val :=
  conn_symm (Quotient.exact (Quotient.out_eq (Quotient.mk (relation Λ D) x)))

theorem rep_eq : rep D x = rep D y ↔ conn D x.val y.val := by
  constructor
  · intro h
    have hc := rep_conn D x
    rw [h] at hc
    exact conn_trans hc (conn_symm (rep_conn D y))
  · intro h
    exact congrArg Quotient.out (Quotient.sound (s := relation Λ D) (a := x) (b := y) h)

theorem rep_idem (D : Finset Bond) (x : ↥Λ) : rep D (rep D x) = rep D x :=
  rep_eq.mpr (conn_symm (rep_conn D x))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component
end
