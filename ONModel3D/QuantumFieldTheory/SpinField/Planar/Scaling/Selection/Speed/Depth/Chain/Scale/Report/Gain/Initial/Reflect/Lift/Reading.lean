module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Value

/-! The common fine-letter reading of a local coarse test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Lift

open MeasureTheory Finset Reference Carrier Readout
open Critical Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root.Block (width tile tile_disjoint)
open Recovery.Layer.Band.Tree (child child_mem combine one)
open Recovery.Letter (Word Sensor)
open Carrier.Spin (cellValue block)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {V W : Finset Site} {f g : (Site → A) → ℝ} {M ℓ ℓ' : ℕ}
    {P : Sensor A 0 ℓ} {Q : Sensor A 0 ℓ'} {ν : ProbabilityMeasure Ω}
    {p q : Letters A} {κ δ κ' δ' : ℝ} (T : Site → Word A M → Law A)

/-- The union of all daughter cells of one set of coarse letters. -/
def region (M : ℕ) (V : Finset Site) : Finset Site := V.biUnion (tile 0 M)

/-- The terminal probabilities at a fixed configuration of fine letters. -/
def rows (w : Site → A) : Reference.Sensor Ω A :=
  ⟨fun _ i => T i (Spin.block M i w),fun _ _ => measurable_const⟩

/-- Use the same terminal rule in the two measurements. -/
def along (f : (Site → A) → ℝ) (w : Site → A) : ℝ :=
  ∫ y, f y ∂(rows T w).given (exterior 0)

theorem polynomial (hf : Reads V f) :
    ∃ g : (↥V → A) → ℝ, (∀ y, 0 ≤ g y) ∧ ∀ (U : Reference.Sensor Ω A) (σ : Ω),
      (∫ w, f w ∂U.given σ) = ∑ y, (∏ i : ↥V, (U.read σ i.val).mass (y i))*g y := by
  obtain ⟨g,hg⟩ := Spin.read_word hf.support
  refine ⟨g,fun y => ?_,fun U σ => ?_⟩
  · let a : A := Classical.choice inferInstance
    let w : Site → A := fun i => if h : i ∈ V then y ⟨i,h⟩ else a
    have he : V.restrict w = y := by
      funext i
      change (if h : i.val ∈ V then y ⟨i.val,h⟩ else a) = y i
      rw [dite_eq_left i.property]
    rw [← he,← hg w]
    exact hf.pos w
  · rw [show f = fun w => g (V.restrict w) from funext hg]
    exact Spin.pick_mean U σ Subtype.val_injective g

theorem reads (hf : Reads V f) : Reads (region M V) (along T f) := by
  refine ⟨?_,fun _ => integral_nonneg hf.pos,fun w => ?_⟩
  · obtain ⟨g,_,hg⟩ := polynomial hf
    intro w v e
    unfold along
    rw [hg,hg]
    refine sum_congr rfl fun y _ => congrArg (·*g y) (prod_congr rfl fun i _ => ?_)
    refine congrArg (fun x => (T i.val x).mass (y i)) (funext fun d => ?_)
    exact e _ (mem_biUnion.mpr ⟨i.val,i.property,child_mem M i.val d⟩)
  · exact (integral_mono (Spin.word_integrable hf.support ((rows T w).given (exterior 0)))
      (integrable_const 1) hf.unit).trans_eq (by simp)

theorem along_mono (hf : Reads V f) (hg : Reads W g) (hle : ∀ w, f w ≤ g w) (w : Site → A) :
    along T f w ≤ along T g w :=
  integral_mono (Spin.word_integrable hf.support _) (Spin.word_integrable hg.support _) hle

theorem along_mul (hf : Reads V f) (hg : Reads W g) (hd : Disjoint V W) :
    along T (f*g) = along T f * along T g :=
  funext fun w => Spin.zone_mul (rows T w) (exterior 0) hd hf.support hg.support

theorem along_left (hf : Reads V f) (hg : Reads W g) (w : Site → A) :
    along T (f*g) w ≤ along T f w :=
  along_mono T (hf.mul hg) hf (fun v => mul_le_of_le_one_right (hf.pos v) (hg.unit v)) _

theorem along_right (hf : Reads V f) (hg : Reads W g) (w : Site → A) :
    along T (f*g) w ≤ along T g w :=
  along_mono T (hf.mul hg) hg (fun v => mul_le_of_le_one_left (hg.pos v) (hf.unit v)) _

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
