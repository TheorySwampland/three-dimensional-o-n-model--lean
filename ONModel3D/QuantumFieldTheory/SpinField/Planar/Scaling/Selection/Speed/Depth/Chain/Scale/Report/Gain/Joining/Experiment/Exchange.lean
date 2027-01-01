module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Invariant

/-! Turn the central box by its ordinary spatial action, extending it by a
permutation on the remaining slots of the physical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Carrier.Spin (turn Covariant carryWord)
open Recovery.Letter.Restart.Symmetry (digit site)
open Recovery.Layer.Band.Tree (child)
open Reading (tip)

namespace Exchange

variable {Z : Finset Site} {g : Group3}

def split (Z : Finset Site) (N : ℕ) : ↥(Z ∪ box N) ≃ ↥(box N) ⊕ ↥(Z \ box N) where
  toFun z := if h : z.val ∈ box N then .inl ⟨z.val,h⟩ else
    .inr ⟨z.val,mem_sdiff.mpr ⟨(mem_union.mp z.property).resolve_right h,h⟩⟩
  invFun
    | .inl z => ⟨z.val,mem_union_right _ z.property⟩
    | .inr z => ⟨z.val,mem_union_left _ (mem_sdiff.mp z.property).1⟩
  left_inv z := by by_cases h : z.val ∈ box N <;> simp [h]
  right_inv := by
    rintro (z|z)
    · simp [z.property]
    simp [(mem_sdiff.mp z.property).2]

def reindex (g : Group3) (e : Equiv.Perm ↥(Z \ box N)) : Equiv.Perm ↥(Z ∪ box N) :=
  (split Z N).trans ((Equiv.sumCongr (digit g.1 N) e).trans (split Z N).symm)

variable (e : Equiv.Perm ↥(Z \ box N))

def inner (Z : Finset Site) (z : ↥(box N)) : ↥(Z ∪ box N) :=
  ⟨z.val,mem_union_right _ z.property⟩

def outer (z : ↥(Z \ box N)) : ↥(Z ∪ box N) :=
  ⟨z.val,mem_union_left _ (mem_sdiff.mp z.property).1⟩

theorem move_inner (g : Group3) (z : ↥(box N)) :
    reindex g e (inner Z z) = inner Z (digit g.1 N z) := by
  have hi (w : ↥(box N)) : inner Z w = (split Z N).symm (.inl w) := rfl
  simp [hi,reindex]

theorem move_outer (g : Group3) (z : ↥(Z \ box N)) :
    reindex g e (outer z) = outer (e z) := by
  have hi (w : ↥(Z \ box N)) : outer w = (split Z N).symm (.inr w) := rfl
  simp [hi,reindex]

theorem cases {P : ↥(Z ∪ box N) → Prop} (hi : ∀ i, P (inner Z i))
    (ho : ∀ z, P (outer z)) : ∀ z, P z := by
  intro z
  obtain ⟨x,rfl⟩ := (split Z N).symm.surjective z
  cases x with
  | inl i => exact hi i
  | inr i => exact ho i

theorem permute {X : Type} {f : ↥(Z \ box N) → X} (hf : Function.Injective f)
    (p : Equiv.Perm X) (h : ∀ i, ∃ j, f j = p (f i)) :
    ∃ e : Equiv.Perm ↥(Z \ box N), ∀ i, f (e i) = p (f i) := by
  choose e he using h
  have hu : Function.Injective e := by
    intro i j hij
    exact hf (p.injective ((he i).symm.trans ((congrArg f hij).trans (he j))))
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hu),he⟩

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
