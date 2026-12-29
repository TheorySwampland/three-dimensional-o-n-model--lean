module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Isometry.Address

/-! # A signed placement of a local probe in a lattice section -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open UniqueCFT.Entropy

/-- Choose the coordinate axes, the direction of each axis, and the origin. -/
structure Pose where
  e : Fin 2 ≃ Fin 2
  σ : Fin 2 → Bool
  a : Sweep.Site

namespace Pose

def atSite (q : Pose) (z : Sweep.Site) : Sweep.Site :=
  Angular.changeSite q.e q.σ z + q.a

theorem atSite_injective (q : Pose) : Function.Injective q.atSite := by
  intro z w h
  funext j
  have hj := congrFun h (q.e.symm j)
  change Angular.changeSite q.e q.σ z (q.e.symm j) + q.a (q.e.symm j) =
    Angular.changeSite q.e q.σ w (q.e.symm j) + q.a (q.e.symm j) at hj
  have he := add_right_cancel hj
  by_cases hσ : q.σ (q.e.symm j) <;> simpa [Angular.changeSite, hσ] using he

/-- Read the placed probe modulo the two cross-sectional periods. -/
def reduce (q : Pose) (b d : ℕ+) (z : Sweep.Site) : Flat.Section b d :=
  Angular.sectionAt (0 : Flat.Section b d) (q.atSite z)

theorem reduce_eq (q : Pose) (b d : ℕ+) (z : Sweep.Site) :
    q.reduce b d z =
      Angular.sectionAt (Angular.sectionAt (0 : Flat.Section b d) q.a)
        (Angular.changeSite q.e q.σ z) := by
  apply Prod.ext <;> simp [reduce, atSite, Angular.sectionAt, Int.cast_add]

/-- Translate the output coordinates. -/
def move (q : Pose) (c : Sweep.Site) : Pose :=
  { q with a := q.a + c }

theorem atSite_move (q : Pose) (c z : Sweep.Site) :
    (q.move c).atSite z = q.atSite z + c := by
  simp only [move, atSite, add_assoc]

/-- Reflect the first output coordinate across zero. -/
def mirrorX (q : Pose) : Pose where
  e := q.e
  σ := fun j => if j = 0 then !q.σ j else q.σ j
  a := fun j => if j = 0 then -(q.a j) else q.a j

theorem atSite_mirrorX (q : Pose) (z : Sweep.Site) (j : Fin 2) :
    q.mirrorX.atSite z j = if j = 0 then -(q.atSite z j) else q.atSite z j := by
  by_cases hj : j = 0
  · subst j
    cases hσ : q.σ 0 <;> simp [atSite, mirrorX, Angular.changeSite, hσ, add_comm]
  · simp [atSite, mirrorX, Angular.changeSite, hj]

/-- Exchange the two output coordinates. -/
def swap (q : Pose) : Pose where
  e := (Equiv.swap 0 1).trans q.e
  σ := q.σ ∘ Equiv.swap 0 1
  a := q.a ∘ Equiv.swap 0 1

theorem atSite_swap (q : Pose) (z : Sweep.Site) (j : Fin 2) :
    q.swap.atSite z j = q.atSite z (Equiv.swap 0 1 j) := rfl

end Pose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
