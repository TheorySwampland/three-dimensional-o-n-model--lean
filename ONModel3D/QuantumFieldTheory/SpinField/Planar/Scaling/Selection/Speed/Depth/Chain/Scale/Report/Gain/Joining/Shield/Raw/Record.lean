module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Pin
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.Positivity

/-! Conditional updates on a finite pattern and its private history.
The discrete evidence may be any equivalence relation. Raw pins are
kept exactly, including sets of continuous spins of zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

structure Evidence (W : Type) where
  pins : Finset Site
  code : W → W → Prop
  equiv : Equivalence code

namespace Evidence

variable {D F : Evidence W} {x y z : (Pattern 2 Λ × W)}

structure same (D : Evidence W) (x y : (Pattern 2 Λ × W)) : Prop where
  raw : ∀ i : ↥Λ, i.val ∈ D.pins → x.1 i = y.1 i
  atom : D.code x.2 y.2

structure Adds (D F : Evidence W) : Prop where
  pins : D.pins ⊆ F.pins
  atom : ∀ a b, F.code a b → D.code a b

theorem self (D : Evidence W) (x : (Pattern 2 Λ × W)) : D.same x x :=
  ⟨fun _ _ => rfl,D.equiv.refl _⟩

theorem same.symm : D.same x y → D.same y x := by
  intro h
  exact ⟨fun i hi => (h.1 i hi).symm,D.equiv.symm h.2⟩

theorem same.trans : D.same x y → D.same y z → D.same x z := by
  intro h g
  exact ⟨fun i hi => (h.1 i hi).trans (g.1 i hi),D.equiv.trans h.2 g.2⟩

theorem Adds.same : D.Adds F → F.same x y → D.same x y := by
  intro h g
  exact ⟨fun i hi => g.1 i (h.1 hi),h.2 _ _ g.2⟩

theorem same.pin : D.same x y → ∀ z : (Pattern 2 Λ × W), Raw.pin D.pins x z = Raw.pin D.pins y z := by
  intro h z
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i.val ∈ D.pins
  · simp [Raw.pin,hi,h.1 i hi]
  simp [Raw.pin,hi]

theorem holds : D.code x.2 y.2 → D.same x (pin D.pins x y) := by
  intro h
  exact ⟨fun i hi => by simp [pin,hi],h⟩

end Evidence

variable [MeasurableSpace W]

structure Weight (Λ : Finset Site) (W : Type) [MeasurableSpace W] where
  value : Pattern 2 Λ × W → ℝ≥0∞
  measurable : Measurable value
  positive : ∀ x, 0 < value x
  upper : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ x, value x ≤ c

namespace Weight

variable (w : Weight Λ W) (D : Evidence W)

def piece (x y : (Pattern 2 Λ × W)) := if D.code x.2 y.2 then w.value (pin D.pins x y) else 0

def mass (x : (Pattern 2 Λ × W)) := ∫⁻ y, w.piece D x y ∂base Λ W

def chance (x y : (Pattern 2 Λ × W)) := (w.mass D x)⁻¹ * w.piece D x y

theorem piece_same {x y : (Pattern 2 Λ × W)} (h : D.same x y) : w.piece D x = w.piece D y := by
  funext z
  have he : D.code x.2 z.2 ↔ D.code y.2 z.2 :=
    ⟨D.equiv.trans (D.equiv.symm h.2),D.equiv.trans h.2⟩
  simp only [piece,he,h.pin z]

theorem chance_same {x y : (Pattern 2 Λ × W)} (h : D.same x y) : w.chance D x = w.chance D y := by
  unfold chance mass
  rw [w.piece_same D h]

variable [Fintype W] [MeasurableSingletonClass W]

theorem measurable_piece : Measurable (Function.uncurry (w.piece D)) := by
  have hc : Measurable (fun u : (Pattern 2 Λ × W) × (Pattern 2 Λ × W) => (u.1.2,u.2.2)) :=
    measurable_fst.snd.prodMk measurable_snd.snd
  exact Measurable.ite (hc (Set.toFinite {u : W × W | D.code u.1 u.2}).measurableSet)
    (w.measurable.comp (measurable_pin D.pins)) measurable_const

theorem measurable_mass : Measurable (w.mass D) :=
  (w.measurable_piece D).lintegral_prod_right

theorem measurable_chance : Measurable (Function.uncurry (w.chance D)) :=
  ((w.measurable_mass D).comp measurable_fst).inv.mul (w.measurable_piece D)

theorem mass_pos (x : (Pattern 2 Λ × W)) : 0 < w.mass D x := by
  have hm : Measurable (w.piece D x) :=
    (w.measurable_piece D).comp (measurable_const.prodMk measurable_id)
  apply (lintegral_pos_iff_support hm).mpr
  have he : (Set.univ : Set (Pattern 2 Λ)) ×ˢ {x.2} ⊆ Function.support (w.piece D x) := by
    rintro ⟨η,v⟩ ⟨_,hv⟩
    change v = x.2 at hv
    subst v
    exact (show 0 < w.piece D x (η,x.2) by
      simp only [piece,D.equiv.refl,ite_true]
      exact w.positive _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono he)
  simp [base,Measure.prod_prod]

omit [MeasurableSingletonClass W] in
theorem mass_ne_top (x : (Pattern 2 Λ × W)) : w.mass D x ≠ ∞ := by
  obtain ⟨c,hc,hu⟩ := w.upper
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => c) ?_) ?_)
  · intro y
    unfold piece
    split
    · exact hu _
    exact bot_le
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)

theorem total (x : (Pattern 2 Λ × W)) : (∫⁻ y, w.chance D x y ∂base Λ W) = 1 := by
  have hm : Measurable (w.piece D x) :=
    (w.measurable_piece D).comp (measurable_const.prodMk measurable_id)
  unfold chance
  rw [lintegral_const_mul _ hm]
  exact ENNReal.inv_mul_cancel (w.mass_pos D x).ne' (w.mass_ne_top D x)

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
