module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Mixture

/-! One finite trial may contain only a bounded range of complete cells.
The level order and the law of its private data are common to all the boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

structure Experiment (B : Type) [Fintype B] (m : ℕ) where
  index : Type
  spin : Type
  localType : index → Type
  [finiteIndex : Fintype index]
  [finiteLetter : ∀ j, Fintype (localType j)]
  [inhabitedLetter : ∀ j, Nonempty (localType j)]
  book : Ordered index localType spin
  mass : (∀ j, localType j) → ℝ
  read : ℕ → (∀ j, localType j) → Site → B
  level : ℕ → ℕ
  order : Monotone level
  rules : ℕ → Site → Word B m → Law B
  initial : Mixture book (level 0) mass
  past : ∀ i x y, Earlier book (level i) x y → read i x = read i y

namespace Experiment

attribute [instance] finiteIndex finiteLetter inhabitedLetter

variable (e : Experiment B m)

abbrev State := ∀ j, e.localType j

def full (i N : ℕ) := Present e.book e.rules e.read e.level i N

def ready (i k N : ℕ) := Covered e.book e.rules e.read e.level i k N

def view (i N : ℕ) := layer e.read i N

def ends (i k N : ℕ) := pair e.read i m k N

theorem later (i : ℕ) : Mixture e.book (e.level i) e.mass := by
  intro f g hf hg h₀
  exact e.initial f g hf hg (fun σ u hu => h₀ σ u (fun x y he =>
    hu x y fun j hj => he j (hj.trans_le (e.order (Nat.zero_le _)))))

theorem mean (h : e.ready i k N) (g : Word (Word B (extent m k) × B) N → ℝ)
    (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    (∑ w, e.mass w * g (e.ends i k N w)) =
      ∑ w, e.mass w * (update e.rules i k (first e.read i m k N w)).mean
        (fun z => g (weave (first e.read i m k N w) z)) := by
  refine draw h e.order (e.later i) ?_ g hg
  intro x y he
  unfold first layer
  rw [e.past i x y he]

end Experiment

variable {ι : Type} {l : Filter ι} {e : ι → Experiment B m} {K : ℕ → Word B m → Law B}

structure Prepared (l : Filter ι) (e : ι → Experiment B m) (K : ℕ → Word B m → Law B) : Prop where
  cover : ∀ i N, ∀ᶠ j in l, (e j).full i N
  tendsto : ∀ i z u y, Tendsto (fun j => ((e j).rules i z u).mass y) l (𝓝 ((K i u).mass y))

theorem Prepared.ready (h : Prepared l e K) (i k N : ℕ) :
    ∀ᶠ j in l, (e j).ready i k N := by
  induction k generalizing N with
  | zero => exact h.cover i N
  | succ k ih => exact (ih (combine N m)).and (h.cover (i+k+1) N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
