module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Moment
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! All finite vectors of independent public heights have full
support. This permits a single choice of quantizer for all free
reference boxes and all locations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open MeasureTheory Metric NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Layer.Band (domain)
open Quantize (Plan)
local notation "Ω" => SpinConfiguration 2

private theorem interval_positive : Measure.IsOpenPosMeasure (volume : Measure unitInterval) := by
  constructor
  rintro U hu ⟨x,hx⟩
  obtain ⟨d,hd,he⟩ := Metric.isOpen_iff.mp hu x hx
  let a : unitInterval := ⟨max 0 ((x:ℝ)-d/2),
    le_max_left _ _,max_le zero_le_one ((sub_le_self _ (half_pos hd).le).trans x.property.2)⟩
  let b : unitInterval := ⟨min 1 ((x:ℝ)+d/2),le_min zero_le_one
    (add_nonneg x.property.1 (half_pos hd).le),min_le_left _ _⟩
  have hab : (a:ℝ) < b := max_lt
    (lt_min one_pos (by linarith only [hd,x.property.1]))
    (lt_min (by linarith only [hd,x.property.2]) (by linarith only [hd]))
  have hs : Set.Icc a b ⊆ U := by
    intro y hy
    have hl : (x:ℝ)-d/2 ≤ y := (le_max_right _ _).trans (show (a:ℝ) ≤ y from hy.1)
    have hr : (y:ℝ) ≤ (x:ℝ)+d/2 := (show (y:ℝ) ≤ b from hy.2).trans (min_le_right _ _)
    apply he
    change dist (y:ℝ) (x:ℝ) < d
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hl,hr,hd]
  exact ne_of_gt (lt_of_lt_of_le
    (by rw [unitInterval.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    (measure_mono hs))

theorem height_positive (q : ℕ) : Measure.IsOpenPosMeasure (volume : Measure (Heights q)) := by
  have := interval_positive
  unfold Heights
  infer_instance

variable {ν : ProbabilityMeasure Ω} {ε : ℝ}

theorem finite (hν : IsFreeBoundaryState betaChi ν) (q r : ℕ) (m : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Heights q)) (P : Plan ↥S (volume : Measure (Heights q))) (d : ℝ), 0 < d ∧
      ∀ (c : Site) (L n : ℕ), 4 ≤ n →
      (∀ v ∈ domain n, (window ν c L q r).Trial volume (continuous_table q r m).measurable
        v (ε / 2 / 2 / Block.pinCost)) →
      ∀ Q : Sensor (P.Alphabet (Row q r × Fin 2)) c L,
        Q.Close ((window ν c L q r).sensor P (continuous_table q r m).measurable)
          (domain n) d → Q.Small n (domain n) ε := by
  have := height_positive q
  obtain ⟨S,P,d,hd,h⟩ := Letter.Window.stable volume (continuous_table q r m)
    (bound_nonneg q r) hε
  exact ⟨S,P,d,hd,fun c L _ hn hg => h (window ν c L q r) hn
    (fun v _ => moment hν c L q r v) hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
end
