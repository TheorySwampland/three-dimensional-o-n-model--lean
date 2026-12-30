module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Compare

/-! The positive upper test obtained by omitting all fine letters in the chosen hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Lift

open MeasureTheory Finset Reference Carrier Readout
open Stress.Fixed.Construction.Mesh.Root.Block (tile)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} {V W O B : Finset Site} {f g : (Site → A) → ℝ}

def fill (O : Finset Site) (w v : Site → A) (i : Site) := if i ∈ O then v i else w i

/-- Maximize over every possible continuation on the omitted sites. -/
def projected (O : Finset Site) (f : (Site → A) → ℝ) (w : Site → A) :=
  ⨆ v, f (fill O w v)

theorem le_projected (hf : Reads V f) (O : Finset Site) (w : Site → A) :
    f w ≤ projected O f w := by
  have hh : BddAbove (Set.range fun v => f (fill O w v)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨v,rfl⟩
    exact hf.unit _
  have he : fill O w w = w := funext fun _ => by simp [fill]
  exact (congrArg f he).symm.trans_le (le_ciSup hh w)

theorem projection (hf : Reads V f) (O : Finset Site) :
    Reads (V \ O) (projected O f) := by
  refine ⟨?_,fun w => (hf.pos w).trans (le_projected hf O w),fun w => ?_⟩
  · intro w v he
    refine iSup_congr fun u => hf.support fun i hi => ?_
    unfold fill
    split
    · rfl
    next hn => exact he i (mem_sdiff.mpr ⟨hi,hn⟩)
  · let : Nonempty (Site → A) := ⟨w⟩
    exact ciSup_le fun _ => hf.unit _

theorem projected_le (hg : Reads W g) (h : ∀ w, f w ≤ g w) (hd : Disjoint W O)
    (w : Site → A) : projected O f w ≤ g w := by
  let : Nonempty (Site → A) := ⟨w⟩
  refine ciSup_le fun v => (h (fill O w v)).trans_eq (hg.support fun i hi => ?_)
  exact ite_eq_right (fun hn => Finset.disjoint_left.mp hd hi hn)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {M : ℕ} {κ : ℝ} (T : Site → Word A M → Law A)

theorem projected_along (hf : Reads V f) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hT : ∀ i y a, κ ≤ (T i y).mass a)
    (hB : ∀ i ∈ V, i ∉ B → Disjoint (tile 0 M i) O)
    (w : Site → A) : projected O (along T f) w ≤ (κ⁻¹)^B.card * along T f w :=
  ciSup_le fun _ => compare T hf hk hk' hT hB fun _ hi => ite_eq_right hi

/-- The projected pair is still paid by a constant times the
probability of the original pair, irrespective of its rarity. -/
theorem projected_mean (hf : Reads V f) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hT : ∀ i y a, κ ≤ (T i y).mass a)
    (hB : ∀ i ∈ V, i ∉ B → Disjoint (tile 0 M i) O)
    (p : Letters A) :
    expect p (projected O (along T f)) ≤ (κ⁻¹)^B.card * expect p (along T f) := by
  unfold Readout.expect
  rw [← integral_const_mul]
  exact integral_mono (Spin.word_integrable (projection (reads T hf) O).support _)
    ((Spin.word_integrable (reads T hf).support _).const_mul _) (projected_along T hf hk hk' hT hB)

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
