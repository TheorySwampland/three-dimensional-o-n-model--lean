module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
public import UniqueCFT.Entropy.Mutual.Plane
public import Mathlib.Order.Filter.Curry

/-! # Joint observations at the scale, volume and bit indices -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory
open UniqueCFT.Entropy

abbrev Patch := ℕ → ℕ → Finset Sweep.Site

abbrev Index := ℕ × ℕ × ℕ

def mesh (l : Filter ℕ) : Filter Index := l.curry (atTop.curry atTop)

instance (l : Filter ℕ) [l.NeBot] : (mesh l).NeBot := by
  constructor
  intro h
  have hh : ∀ᶠ _ in mesh l, False := by rw [h]; simp
  change ∀ᶠ _ in l, ∀ᶠ _ : ℕ in atTop, ∀ᶠ _ : ℕ in atTop, False at hh
  obtain ⟨_,hn⟩ := hh.exists
  obtain ⟨_,hk⟩ := hn.exists
  exact hk.exists.choose_spec

theorem eventually_mesh {l : Filter ℕ} {f : Index → Prop} :
    (∀ᶠ u in mesh l, f u) ↔ ∀ᶠ i in l, ∀ᶠ n in atTop, ∀ᶠ k in atTop, f (i,n,k) := Iff.rfl

namespace Patch

abbrev space (A : Patch) (p : Index) :=
  UniqueCFT.Entropy.Pattern (Plane.block p.2.2 (A p.1 p.2.1))

def remove (A B : Patch) : Patch := fun i n => B i n \ A i n

def joint (A B : Patch) (p : Index) :
    Matrix (space A p × space (remove A B) p) (space A p × space (remove A B) p) ℝ :=
  Mutual.finiteJoint (Plane.data (Plane.sample p.2.1)) (Plane.block p.2.2 (Plane.layer p.2.1))
    (Plane.block_disjoint p.2.2 (show Disjoint (A p.1 p.2.1)
      (remove A B p.1 p.2.1) from disjoint_sdiff_self_right))

theorem positive (A B : Patch) (p : Index) : (joint A B p).PosSemidef :=
  Mutual.finiteJoint_posSemidef _ _ _

theorem normalized (A B : Patch) (p : Index) : (joint A B p).trace = 1 :=
  Mutual.trace_finiteJoint _ _ _

def cost (A B : Patch) (p : Index) : ℝ := Mutual.info (joint A B p)

end Patch
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
