module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read

/-! The two one-sided subspaces share the same finite-word Hilbert
space. Their coefficients are bounded only in the reference L² norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open Critical (Spacing)
open Filter
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open Law (Words root reference)
open scoped Topology Real ComplexConjugate

abbrev H (V : Ultrafilter Index) := Ultra.Space V Wave.Layer

abbrev Coeff := ∀ p : Index, Words p → ℂ

variable (V : Ultrafilter Index) (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)

def ignores (D : Set ℂ) (p : Index) (f : Words p → ℂ) : Prop :=
  ∀ x y, Wave.rest (Law.bits a D p) x = Wave.rest (Law.bits a D p) y → f x = f y

/-- Coefficients representing the side that omits D. -/
def slots (D : Set ℂ) : Set (H V) :=
  {x | ∃ (ξ : Ultra.sections Wave.Layer) (f : Coeff),
    (∀ᶠ p in V, ignores a D p (f p) ∧
      ∀ w, ξ.val p w = f p w * (root a X Y hd).val p w) ∧
    Ultra.vector V ξ = x}

def ops (S : Set (ℕ → Reading)) : Set (H V →L[ℂ] H V) := Magnetic.op V '' S

def wide (S T : Set (ℕ → Reading)) : Submodule ℂ (H V) :=
  closed (applied (ops V T) (applied (ops V S) (slots V a X Y hd (X ∪ Y))))

theorem ignores.mono {a : ℕ → Spacing} {X Y : Set ℂ} {p : Index} {f : Words p → ℂ}
    (h : ignores a Y p f) (hXY : X ⊆ Y) : ignores a X p f := by
  intro x y he
  apply h
  have hsub : Law.bits a X p ⊆ Law.bits a Y p := by
    intro k hk
    rw [Law.mem_bits] at hk ⊢
    exact ⟨hk.1,hXY hk.2⟩
  exact congrArg (Wave.restrictBits (Finset.sdiff_subset_sdiff_right (Patch.total p) hsub)) he

theorem ignores.mul {a : ℕ → Spacing} {D : Set ℂ} {p : Index} {f g : Words p → ℂ}
    (hf : ignores a D p f) (hg : ignores a D p g) :
    ignores a D p (fun w => f w * g w) :=
  fun x y h => congrArg₂ (· * ·) (hf x y h) (hg x y h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
end
