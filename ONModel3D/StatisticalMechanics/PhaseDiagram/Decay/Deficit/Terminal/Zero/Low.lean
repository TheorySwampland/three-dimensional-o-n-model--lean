module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Zero.Part
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Average

/-! Uniform unmarked estimate under any bipartition and any translated slot
restrictions. Applies to the signed cumulant and to the entrywise absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition Cumulant.Count
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R : ℕ} {w C : ℝ} {J : Type} [Fintype J] [DecidableEq J]

/-- The scaled zero-field cumulants at the original sites. -/
abbrev baseJet (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) (x : J → Site) : ℝ :=
  Tensor.joint (state ν.toMeasure) (signalAt i j ν R) x

theorem Signed.low (h : Signed i j ν R C) (hw : 1/R ≤ w) (hw' : w ≤ 1)
    (h₂ : 2 ≤ Fintype.card J) (h₃ : Fintype.card J ≤ 3)
    (s : J → Prop) [DecidablePred s] (hs : ∃ a, s a) (hs' : ∃ a, ¬s a)
    (χ : ℝ → ℝ) (hχ : ∀ x, |χ x| ≤ |x|) :
    Cross (13/4) (bend s (fun x : J → ↥(slab 1 w R) =>
      χ (baseJet i j ν R fun a => (x a).val))) (C*w^(1/50:ℝ)) := by
  classical
  rw [cross_iff]
  refine partition_cross (isCross (by norm_num : (2:ℝ) ≤ 13/4))
    (fun h => Cross.transpose (by norm_num) h) ?_ h₃ s hs hs'
  intro a
  let e := Fintype.equivFin J
  let G := fun x : Fin (Fintype.card J) → ↥(slab 1 w R) =>
    χ (zero i j ν R (slab 1 w R) x)
  intro _
  refine slot_relabel (isCross (by norm_num : (2:ℝ) ≤ 13/4)) e a (G := G) ?_ ?_
  · intro x
    have : Nonempty (Fin (Fintype.card J)) := ⟨e a⟩
    exact congrArg χ (joint_equiv (state ν.toMeasure)
      (scaled i j ν R (slab 1 w R)) e.symm x).symm
  · exact h w hw hw' _ h₂ h₃ _ _ fun x y => hχ _

theorem slide_inj (p : ℤ) : Function.Injective (slide p) := by
  intro x y h
  have h' := congrArg (slide (-p)) h
  simpa only [slide_slide,add_neg_cancel,Mirror.slide_zero] using h'

theorem Signed.shift (h : Signed i j ν R C) (hν : IsReflectionPositiveState ν.toMeasure)
    (hw : 1/R ≤ w) (hw' : w ≤ 1) (h₂ : 2 ≤ Fintype.card J) (h₃ : Fintype.card J ≤ 3)
    (s : J → Prop) [DecidablePred s] (hs : ∃ a, s a) (hs' : ∃ a, ¬s a)
    {D : Finset Site} {S : J → Finset Site} {p : ℤ}
    (hk : ∀ a, ∀ x ∈ S a, slide p x ∈ slab 1 w R) :
    Cross (13/4) (bend s (clip D S (baseJet i j ν R))) (C*w^(1/50:ℝ)) := by
  apply Cross.move (by norm_num) s _ (slide_inj p) hk (G := baseJet i j ν R)
  · exact fun x => (joint_shift hν p x _).symm
  · exact h.low hw hw' h₂ h₃ s hs hs' id (fun _ => le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
