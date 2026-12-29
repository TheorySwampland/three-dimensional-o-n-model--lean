module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Basis
import Mathlib.Data.Rat.Encodable

/-! For a pair of windows moving with the radius ratio, a strict
upper level of the physical reading can be met at a smaller ratio.
Only the first point below each rational level can be exceptional.
The same choice works for countably many fixed interior probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def domain (A B : ℝ → Set ℂ) (κ : ℝ) : Prop :=
  κ ∈ Ioo (1:ℝ) 2 ∧ Disjoint (closure (A κ)) (closure (B κ))

def Regular (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (A B : ℝ → Set ℂ) (κ : ℝ) : Prop :=
  domain A B κ → ∀ y : ℝ, mutualInfo Ω (M (A κ)) (M (B κ)) < y →
    ∃ s : ℝ, s < κ ∧ domain A B s ∧ mutualInfo Ω (M (A s)) (M (B s)) < y

def Probed (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (B : ℝ → Set ℂ) (κ : ℝ) : Prop :=
  ∀ p : ProbeIndex, Regular Ω M (fun _ => probeBase p) B κ

variable (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (A B : ℝ → Set ℂ)

theorem exceptional : {κ | ¬ Regular Ω M A B κ}.Countable := by
  let D (q : ℚ) := {κ | domain A B κ ∧ mutualInfo Ω (M (A κ)) (M (B κ)) < (q:ℝ)}
  have hc (q : ℚ) : {x | IsLeast (D q) x}.Countable :=
    Set.Subsingleton.countable fun _ hx _ hy => IsLeast.unique hx hy
  refine (countable_iUnion hc).mono ?_
  intro κ hκ
  change ¬ Regular Ω M A B κ at hκ
  unfold Regular at hκ
  push Not at hκ
  obtain ⟨hd,y,hy,hb⟩ := hκ
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hy
  refine mem_iUnion.mpr ⟨q,⟨hd,hq⟩,?_⟩
  intro s hs
  exact le_of_not_gt fun h => (hs.2.trans hq').not_ge (hb s h hs.1)

theorem probe_exceptional : {κ | ¬ Probed Ω M B κ}.Countable := by
  refine (countable_iUnion fun p : ProbeIndex => exceptional Ω M (fun _ => probeBase p) B).mono ?_
  intro κ hκ
  by_contra h
  exact hκ fun p => Classical.byContradiction fun h' => h (mem_iUnion.mpr ⟨p,h'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
