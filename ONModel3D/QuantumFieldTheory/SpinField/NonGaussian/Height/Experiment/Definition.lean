module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Mass

/-! The screening at a segment sees the height through that segment
and the gradient from strictly earlier ones. The admissible order
identifies both functions without choosing an occurrence of the segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open Budget Wave MeasureTheory

abbrev Table := ℕ → Coeff

def past (l : List Segment) (s : Segment) : List Segment :=
  l.filter fun t => decide (s.v < t.v)

def value (δ : ℝ) (k₀ k : ℕ) (l : List Segment) (s : Segment) (ω : Table) :=
  height ω δ k₀ k (past l s ++ [s])

def slope (δ : ℝ) (k₀ k : ℕ) (l : List Segment) (s : Segment) (ω : Table) (x : Space) :=
  ‖fderiv ℝ (height ω δ k₀ k (past l s)) x‖

def events {I : Type} (loc : I → Site) (K A δ : ℝ) (k₀ k : ℕ) (l : List Segment) :
    Event I Table := test loc K A (value δ k₀ k l) (slope δ k₀ k l)

variable {X : ℕ → ℝ} {δ η K A : ℝ} {k₀ k J N : ℕ} {s : Segment} {L M : List Segment}

theorem past_eq (hL : Admissible X η k₀ k J N (L ++ s::M)) (hk₀ : 0 < k₀) (hk : 0 < k) :
    past (L ++ s::M) s = L := by
  obtain ⟨_,hq,ht⟩ := List.pairwise_append.mp hL.ordered
  have hp : L.filter (fun t => decide (s.v < t.v)) = L := by
    refine List.filter_eq_self.mpr fun t h => decide_eq_true ?_
    exact lt_of_le_of_lt (ht t h s List.mem_cons_self).1
      ((hL.valid t (List.mem_append_left _ h)).lt hk₀ hk)
  have hn : (s::M).filter (fun t => decide (s.v < t.v)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun t h => ?_
    rw [decide_eq_true_eq,not_lt]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_rfl
    · exact (List.pairwise_cons.mp hq).1 t h |>.1.trans
        ((hL.valid s (by simp)).lt hk₀ hk).le
  rw [past,List.filter_append,hp,hn,List.append_nil]

theorem measurable_events {I : Type} (loc : I → Site) (K A δ : ℝ) (k₀ k : ℕ)
    (l : List Segment) (s : Segment) (x : I) (w : List I) :
    MeasurableSet (events loc K A δ k₀ k l s x w) := by
  have : OpensMeasurableSpace Coeff := inferInstance
  have : SecondCountableTopology Coeff := inferInstance
  have : OpensMeasurableSpace Table := Pi.opensMeasurableSpace
  refine measurableSet_test (F := value δ k₀ k l) (G := slope δ k₀ k l)
    (fun z => (continuous_height_at δ k₀ k _ z).measurable) ?_ x w
  intro z
  exact ((continuous_fderiv_height δ k₀ k (past l s)).comp
    (continuous_id.prodMk (continuous_const (y := z)))).norm.measurable

theorem positive_slope (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : Table) (x : Space) :
    0 < slope δ k₀ k (L ++ s::M) s ω x := by
  rw [slope,past_eq hL hk₀ hk]
  exact (before hL hk₀ hk hδ (by linarith only [hsm]) ω).pos x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
