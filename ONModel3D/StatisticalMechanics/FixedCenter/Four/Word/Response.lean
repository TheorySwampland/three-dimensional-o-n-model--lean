module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Interpolation

/-! The auxiliary field is chosen from the absolute values of the given record coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Change (Moment)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {G : Graph N V E} {s t C D K : ℝ}
  {ν : Measure (Snapshot N V E)} {p k : Bool} {b : Profile N V E → Side E → ℝ}

def offer (t : ℝ) (b : Profile N V E → Side E → ℝ) (r : Profile N V E) (i : Side E) :=
  tiltSize t * |b r i|

def response (G : Graph N V E) (s t : ℝ) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (x : Snapshot N V E) :=
  auxiliary (graph G) (Velocity.word G p k) (rates G s (View.record G s x))
    (offer t b (View.record G s x))

def paid (G : Graph N V E) (s t : ℝ) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (x : Snapshot N V E) :=
  payment (graph G) (Velocity.word G p k) (rates G s (View.record G s x))
    (offer t b (View.record G s x))

def momentSum (G : Graph N V E) (s t : ℝ) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (η : Side E → XY.Charge (Table V E)) (d : ℕ)
    (x : Snapshot N V E) :=
  ∑ i, response G s t p k b x (η i) ^ d

def weighted (G : Graph N V E) (s : ℝ) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (x : Snapshot N V E) :=
  ∑ i, b (View.record G s x) i * observe G s (Velocity.word G p k i) x

omit [Fintype V] [Fintype E] in
theorem measurable_offer (t : ℝ) (hb : Measurable b) :
    Measurable (offer t b) := by
  refine Measurable.of_eval fun i => ?_
  exact measurable_const.mul ((measurable_pi_apply i).comp hb).abs

omit [Fintype V] [Fintype E] in
theorem offer_nonneg (ht : Small t) (b : Profile N V E → Side E → ℝ)
    (r : Profile N V E) (i : Side E) : 0 ≤ offer t b r i :=
  mul_nonneg ht.tilt_pos.le (abs_nonneg _)

theorem response_nonneg (G : Graph N V E) (hs : 0 < s) (ht : Small t) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (x : Snapshot N V E) (q : XY.Charge (Table V E)) :
    0 ≤ response G s t p k b x q :=
  auxiliary_nonneg _ _ (View.nonneg G hs x) (offer_nonneg ht b _) _

theorem paid_nonneg (G : Graph N V E) (hs : 0 < s) (ht : Small t) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (x : Snapshot N V E) :
    0 ≤ paid G s t p k b x :=
  payment_nonneg _ _ (View.nonneg G hs x) (offer_nonneg ht b _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
