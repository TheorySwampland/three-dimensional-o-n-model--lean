module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Panel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Bulk.Energy

/-! The actual finite feedback sees only an exponentially small
contribution from any function of the outer fine letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open MeasureTheory NonGaussian Reference
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (word combine)
open Recovery.Letter (Word)
open Meet.Reading (positive project)
open Meet.Taylor (table kernel direction)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r k m n s : ℕ} {K : Channel (width r) A} {p q : Letters A}

abbrev shell (r n s : ℕ) := box (combine s r) \ box (combine n r)

def outside (r n s : ℕ) (g : (↥(shell r n s) → A) → ℝ)
    (w : Word A (combine s r)) :=
  g (project Finset.sdiff_subset w)

def pairing (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
    (s : ℕ) (f : Word A s → ℝ) (G : Word A (combine s r) → ℝ) :=
  Meet.Coefficient.feedback (table q hq (box (combine s r)))
    (kernel (Meet.Terminal.support hc s)) G (fun x => f (Tree.extract (Tree.le_combine s r) x))

theorem pairing_direction (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
    (p : Letters A) (s : ℕ) (f : Word A s → ℝ) :
    pairing hc hq s f (direction p q _) =
      Variation.variation p hq (Critical.Cut.box_subset (Tree.le_combine s r))
        (Meet.Terminal.support hc s) f := rfl

theorem second_outside (q : Letters A) (r n s : ℕ) (g : (↥(shell r n s) → A) → ℝ) :
    Meet.Mixing.second q (box (combine s r)) (outside r n s g) =
      Meet.Mixing.second q (shell r n s) g := by
  unfold Meet.Mixing.second Meet.Mixing.mean
  rw [← Meet.Bulk.cylinder,← Meet.Bulk.cylinder]
  rfl

theorem outer {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {r m n s : ℕ} {K : Channel (width r) A} {q : Letters A}
        (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
        (hm : m ≤ n) (hn : n ≤ s) {B : ℝ} (f : Word A m → ℝ)
        (g : (↥(shell r n s) → A) → ℝ),
        (m+16 ≤ n → Tree.Visits ν q.toMeasure id (Meet.Terminal.rule hc) n δ) →
        0 ≤ B → (∀ w, |f w| ≤ B) →
        |pairing hc hq s (fun w => f (Tree.extract (hm.trans hn) w)) (outside r n s g)| ≤
          C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B * Meet.Mixing.second q (shell r n s) g := by
  obtain ⟨δ,C,c,hδ,hC,hc,hs⟩ := screen hν
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ _ r m n s K q hc hq hm hn B f g hv hB hf
  rw [pairing,feedback hc hq]
  exact hs (k := m) hc (f := f) g (Tree.le_combine m r) hm hn hv hB hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
