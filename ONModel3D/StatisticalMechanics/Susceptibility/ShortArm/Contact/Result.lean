module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact.Field
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Inside.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! An internal connection reads a subset of the nonnegative contributions
to the transverse pair on the true periodic graph with an added wall.
No upper bound or sign restriction on the perpendicular fields is needed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact

open FixedCenter.Large.Response (tilt continuous_tilt)
open QuantumFieldTheory.SpinField.Critical.Cut (box_subset)

variable {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
  {N : ℕ+} {a j : Fin N} {β : ℝ} {p : Site →+ I} {r : ℕ} {x y : Site}

open Classical in
theorem pair_le (hβ : 0 ≤ β) (haj : a ≠ j)
    (hi : Set.InjOn p (box (r+2) : Set Site)) (hx : x ∈ box r) (hy : y ∈ box r) (h b : ℝ) :
    let H := ShortArm.Wall.add (tilt β p j h) j ((Wire.wall r).image p) b
    LeeYang.mean H (fun τ =>
      let σ : Pattern N (box r) := fun i => τ (p i.val)
      |Flag.axis a σ x| * |Flag.axis a σ y| *
        Flag.test β a (box r) (fun A => if Flag.conn A x y then 1 else 0) σ) ≤
      Wire.pair H a (p x) (p y) := by
  have hI : Set.InjOn p (box r : Set Site) := hi.mono (Finset.coe_subset.mpr
    (box_subset (Nat.le_add_right _ _)))
  exact Inside.compare hβ (ShortArm.Wall.add_continuous (continuous_tilt β p j h)
    j ((Wire.wall r).image p) b) a (fun i : ↥(box r) => p i.val) ⟨x,hx⟩ ⟨y,hy⟩
      fun A _ => marked_nonneg hβ haj hI h b ((Wire.wall r).image p) A (p x) (p y)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact
