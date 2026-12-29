module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback.Bound
import Mathlib.Tactic.Positivity

/-! Remove an arbitrary term carried by the outer fine shell.
The near test used to screen it need only approximate the full test
in the current input law. -/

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

open Meet.Reading (Hilbert)

def remove (p q : Letters A) (r n s : ℕ)
    (g : (↥(shell r n s) → A) → ℝ) : Word A (combine s r) → ℝ :=
  direction p q (box (combine s r)) - outside r n s g

theorem difference (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
    (p : Letters A) (n s : ℕ) (f : Word A s → ℝ) (g : (↥(shell r n s) → A) → ℝ) :
    Variation.variation p hq (Critical.Cut.box_subset (Tree.le_combine s r))
        (Meet.Terminal.support hc s) f - pairing hc hq s f (remove p q r n s g) =
      pairing hc hq s f (outside r n s g) := by
  rw [← pairing_direction hc hq]
  simp only [remove,pairing,map_sub,_root_.sub_apply,sub_sub_cancel]

theorem discard {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {r m n s : ℕ} {K : Channel (width r) A} {q : Letters A}
        (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
        (p : Letters A) (_hm : m ≤ n) (_hn : n ≤ s) {B : ℝ}
        (f : Word A s → ℝ) (f₀ : Word A m → ℝ) (g : (↥(shell r n s) → A) → ℝ),
        (m+16 ≤ n → Tree.Visits ν q.toMeasure id (Meet.Terminal.rule hc) n δ) →
        0 ≤ B → (∀ w, |f₀ w| ≤ B) →
        let e := ‖(Hilbert.tests q).expand (box s) f - (Hilbert.tests q).expand (box m) f₀‖
        |Variation.variation p hq (Critical.Cut.box_subset (Tree.le_combine s r))
          (Meet.Terminal.support hc s) f - pairing hc hq s f (remove p q r n s g)| ≤
          (2*e + C * (1+(n:ℝ)) * Real.exp (-(c*((n:ℝ)-m))) * B) * Meet.Mixing.second q (shell r n s) g := by
  obtain ⟨δ,C,c,hδ,hC,hc,houter⟩ := outer hν
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ _ r m n s K q hc hq p hm hn B f f₀ g hv hB hf e
  let u := fun w => f₀ (Tree.extract (hm.trans hn) w)
  let X := pairing hc hq s f (outside r n s g)
  let Y := pairing hc hq s u (outside r n s g)
  have hY := houter hc hq hm hn f₀ g hv hB hf
  have he : (Hilbert.tests q).expand (box m) f₀ = (Hilbert.tests q).expand (box s) u :=
    (Hilbert.tests q).expand_refine (Critical.Cut.box_subset (hm.trans hn)) f₀
  have hd : |X - Y| ≤ 2*e * Meet.Mixing.second q (shell r n s) g := by
    unfold e
    rw [he,← second_outside q r n s g]
    exact Interior.change hc hq s f u (outside r n s g)
  rw [difference,add_mul]
  calc
    |X| = |X - Y + Y| := by rw [sub_add_cancel]
    _ ≤ |X - Y| + |Y| := abs_add_le _ _
    _ ≤ _ := add_le_add hd hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
