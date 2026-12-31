module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Restart

/-! Embed all original nodes above the added depth. The original daughters
are read as the terminal outputs of the extra lower trees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} {m i N : ℕ}

variable {L R : Layout m} {k : ℕ} {b : U → B}

structure Extends (L R : Layout m) (k : ℕ) : Prop where
  node : ∀ i z, (i,z) ∈ L.nodes → (k+1+i,z) ∈ R.nodes
  child : ∀ i z, (i+1,z) ∈ L.nodes → ∀ d, R.down (k+1+i) z d = L.down i z d

namespace Extends

variable (h : Extends L R k)

def embed (z : ↥L.nodes) : ↥R.nodes :=
  ⟨(k+1+z.val.1,z.val.2),h.node _ _ z.property⟩

theorem injective : Function.Injective h.embed := by
  intro x y he
  have ht := congrArg Subtype.val he
  exact Subtype.ext (Prod.ext (Nat.add_left_cancel (congrArg Prod.fst ht)) (show (h.embed x).val.2 = (h.embed y).val.2 from congrArg Prod.snd ht))

variable [Nonempty U]

def project (b : U → B) (x : R.State B U) : L.State B U
  | .inl p => R.word b k x p.1.val p.2
  | .inr z => x (.inr (h.embed z))

theorem input [Nonempty B] (x : R.State B U) {z : Site} (hz : z ∈ L.leaf) :
    L.input (h.project b x) z = R.word b k x z := L.input_eq _ hz

theorem atom (x : R.State B U) {z : Site} (hz : (i,z) ∈ L.nodes) :
    L.atom i (h.project b x) z = R.atom (k+1+i) x z := by
  rw [L.atom_eq _ hz,R.atom_eq _ (h.node _ _ hz)]
  rfl

theorem word (x : R.State B U) {z : Site} (hz : (i+1,z) ∈ L.nodes) :
    L.word b i (h.project b x) z = R.word b (k+1+i) x z := by
  funext d
  rw [Layout.word,Layout.word,h.child i z hz d,h.atom x (L.closed i z hz d)]

local instance (priority := 2000) indexDecidable (L : Layout m) : DecidableEq L.Index :=
  fun x y => Classical.propDecidable (x = y)

theorem update (x : R.State B U) (z : ↥L.nodes) (u : U) :
    h.project b (Function.update x (.inr (h.embed z)) u) =
      Function.update (h.project b x) (.inr z) u := by
  funext j
  cases j with
  | inl p =>
    rw [Function.update_of_ne (by simp : Sum.inl p ≠ (Sum.inr z : L.Index))]
    change R.word b k (Function.update x (.inr (h.embed z)) u) p.1.val p.2 = R.word b k x p.1.val p.2
    have he : ∀ j, R.level j < k+2 → Function.update x (.inr (h.embed z)) u j = x j := by
      intro v hv
      apply Function.update_of_ne
      rintro rfl
      change k+1+z.val.1+1 < k+2 at hv
      omega
    rw [Rows.word_eq (b := b) k he]
  | inr w =>
    by_cases hw : w = z
    · subst w
      rw [Function.update_self]
      exact Function.update_self ..
    rw [Function.update_of_ne (show (Sum.inr w : L.Index) ≠ .inr z from fun eq => hw (Sum.inr.inj eq))]
    exact Function.update_of_ne (show (Sum.inr (h.embed w) : R.Index) ≠ .inr (h.embed z) from fun eq => hw (h.injective (Sum.inr.inj eq))) ..

end Extends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
