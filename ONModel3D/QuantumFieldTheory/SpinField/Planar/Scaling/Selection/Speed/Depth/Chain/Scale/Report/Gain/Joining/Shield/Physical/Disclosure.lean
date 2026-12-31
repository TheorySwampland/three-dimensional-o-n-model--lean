module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Stopped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Uniform

/-! The ordinary first probe of a graded parent has a discrete
prefix, a discrete band, and a discrete observation of its new
data. All three are read through the same stopped letter vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics
open History (Stage grade)
open Layer (Spot Sensor Issue)
open Raw (Evidence Weight)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} {m : ℕ} {L : Experiment.Layout m}
    {s : List (History.Stage (Word B m × U))} {b : U → B}
    {q : Spot L s.length} {a : ℕ} {σ : Sensor L}

def acquired (σ : Sensor L) (b : U → B) (s : List (History.Stage (Word B m × U)))
    (q : Spot L s.length) :=
  (q.known σ b s).join (Issue.one σ b s q.home)

private theorem parent (h : q.Above a) :
    ∃ z g, q.home = Sum.inr (z,g) := by
  have hh := h.mothers _ q.root
  cases he : q.home with
  | inl p =>
    rw [he] at hh
    exact (Nat.not_lt_zero _ hh).elim
  | inr w => exact ⟨w.1,w.2,rfl⟩

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {w : Weight L.region (L.State B U)}

theorem known_record (h : q.Above a) (w : Weight L.region (L.State B U)) :
    (q.probe σ b s w).known = Evidence.record (q.known σ b s).represent.choose := by
  apply as_record
  have hp := h.no_pins (σ := σ) (b := b) (w := w)
  change (q.known σ b s).pins ∪ ∅ = ∅ at hp
  rwa [union_empty] at hp

theorem obtained (h : q.Above a) (x y : Pattern 2 L.region × L.State B U)
    (he : (acquired σ b s q).represent.choose x.2 = (acquired σ b s q).represent.choose y.2) :
    (q.probe σ b s w).read.view x = (q.probe σ b s w).read.view y := by
  apply Evidence.view_eq.mpr
  have hp : (acquired σ b s q).pins = ∅ := by
    change (q.probe σ b s w).known.pins ∪ (Issue.one σ b s q.home).pins = ∅
    obtain ⟨z,g,hz⟩ := parent h
    rw [known_record h w,hz,Issue.one_pins]
    exact empty_union _
  change (acquired σ b s q).same x y
  generalize hd : acquired σ b s q = D at he hp ⊢
  have hu := D.represent.choose_spec.1 x.2
  rw [he] at hu
  exact ⟨fun i hi => (notMem_empty _ (hp ▸ hi)).elim,
    D.equiv.trans hu (D.equiv.symm (D.represent.choose_spec.1 y.2))⟩

theorem report_read (h : q.Above a) (w : Weight L.region (L.State B U)) :
    reads b q.tree a (fun x => (((q.known σ b s).represent.choose x,stopped q.middle b x),
      (acquired σ b s q).represent.choose x)) := by
  intro x y he ht
  let D := (q.probe σ b s w).fixed
  have hv := h.reads (σ := σ) (b := b) (w := w) x y he ht
  have hd : D.code x y := by
    have hx := D.represent.choose_spec.1 x
    change D.represent.choose x = D.represent.choose y at hv
    rw [hv] at hx
    exact D.equiv.trans hx (D.equiv.symm (D.represent.choose_spec.1 y))
  refine Prod.ext (Prod.ext ((q.known σ b s).represent.choose_spec.2 _ _ hd.1)
    (Eq.symm hd.2)) ((acquired σ b s q).represent.choose_spec.2 _ _ ⟨hd.1,?_⟩)
  obtain ⟨z,g,hz⟩ := parent h
  have hm := q.root
  rw [hz] at hm ⊢
  have ha := h.mothers _ hm
  have hj := ht _ (q.contains hm) ha
  cases g with
  | none => exact (common hj).symm
  | some i =>
    refine congrArg (grade s i) (Prod.ext (funext fun d => ?_) hj.symm)
    have hx := q.closed _ (q.contains hm) d
    have hv := daughter_level z d
    change a < L.level (Sum.inr z) at ha
    by_cases h₀ : L.level (daughter L z d) = a
    · exact (he _ hx h₀).symm
    exact (common (ht _ hx (by omega))).symm

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
