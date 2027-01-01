module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Depends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Register

/-! At stage j only the parents still needed by the test and the previously frozen letters can affect the answer. Never store a letter from an unused child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {V Y : Finset Site}

def overwrite (j : ℕ) (z : ↥L.nodes → B) (x : ↥V → B) (i : ↥L.nodes) :=
  if hi : i.val.1 = j ∧ i.val.2 ∈ V then x ⟨i.val.2,hi.2⟩ else z i

def freeze (A : Finset L.Index) (j : ℕ) (z : ↥L.nodes → B) (x : ↥V → B) (i : ↥L.nodes) :=
  if Sum.inr i ∈ A then overwrite j z x i else z i

def waiting (j : ℕ) (z : ↥L.nodes → B) (x : ↥V → B) :=
  later q K ha g j (overwrite j z x)

def CoversLayer (A : Finset L.Index) (j : ℕ) (V : Finset Site) :=
  ∀ i ∈ layer A j, i.val.2 ∈ V

omit [Fintype B] in
theorem freeze_uses (z : ↥L.nodes → B) {x y : ↥V → B}
    (h : ∀ i : ↥V, i.val ∈ Stop.sites A j → x i = y i) :
    freeze A j z x = freeze A j z y := by
  funext i
  unfold freeze
  split
  next h₀ =>
    unfold overwrite
    split
    next h₁ => exact h _ ((Stop.sites_iff _).mpr ⟨i,h₀,Prod.ext h₁.1 rfl⟩)
    rfl
  rfl

theorem waiting_uses (j : ℕ) (z : ↥L.nodes → B) {x y : ↥V → B}
    (h : ∀ i : ↥V, (∃ l ∈ layer A j, l.val.2 = i.val) → x i = y i) :
    waiting q K ha g j z x = waiting q K ha g j z y := by
  refine later_uses q K ha g j _ _ ?_
  intro i hi
  unfold overwrite
  split
  next he => exact h _ ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,he.1⟩,rfl⟩
  rfl

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
