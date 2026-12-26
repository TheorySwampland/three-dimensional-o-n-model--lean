module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Result
import Mathlib.Tactic

/-! Joint measurability of the error, restricted to bounded centers, is
needed when passing from the Gaussian mesh to the law of all data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream MeasureTheory Filter Finset

variable {N : ℕ+} {V E : Type} {b K s : ℝ} {m n : ℕ}

def boundedWorld (N : ℕ+) (V E : Type) (K : ℝ) (m : ℕ) : Set (World N V E m) :=
  {ω | Bounded K ω.1}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (t : E → ℝ)

omit [DecidableEq V] [DecidableEq E] in
theorem boundedWorld_measurable : MeasurableSet (boundedWorld N V E K m) :=
  (compact_base N V E K).isClosed.measurableSet.preimage measurable_fst

def restricted (b K : ℝ) (n : ℕ) : World N V E (2*n) → ℝ :=
  (boundedWorld N V E K (2*n)).indicator (fun ω => error G t ω.1 b n ω.2)

variable (hb : 0 < b) (hK : b*K ≤ 1/8)
include hb hK

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem continuous_reading (hs : s ∈ Ito.slab b) (k : ℕ)
    {f : Base N V E → Ito.Scalar (Index E)}
    (hf : ∀ p, Valid G p → ContinuousAt (fun z : Event N V E => f z.1 z.2.1 z.2.2) p) :
    ContinuousOn (fun ω : World N V E m => f ω.1 s (X ω.2 k)) (boundedWorld N V E K m) := by
  have hc : Continuous (fun ω : World N V E m => (ω.1,s,X ω.2 k)) :=
    continuous_fst.prodMk (continuous_const.prodMk ((continuous_X _).comp continuous_snd))
  intro ω hw
  change Bounded K ω.1 at hw
  exact ((hf _ (hw.valid G hb hK hs (X ω.2 k))).comp
    (f := fun z : World N V E m => (z.1,s,X z.2 k)) hc.continuousAt).continuousWithinAt

theorem continuous_drift (hs : s ∈ Ito.slab b) (k : ℕ) :
    ContinuousOn (fun ω : World N V E m =>
      Ito.drift (cutPressure G t ω.1) (cutField G t ω.1) s (X ω.2 k))
      (boundedWorld N V E K m) := by
  refine (((continuous_reading G hb hK hs k (f := fun q => Ito.dt (cutPressure G t q))
    (fun _ h => (h.pressure_regular t).cont_time)).add
    ((continuousOn_finsetSum univ fun i _ => ?_).div_const 2)).sub
    (continuousOn_finsetSum univ fun i _ => ?_)).add
    (continuousOn_finsetSum univ fun i _ => ?_)
  · exact continuous_reading G hb hK hs k
      (f := fun q s x => Ito.hess (cutPressure G t q) s x i i)
      (fun _ h => (h.gradient_regular t i).cont_space i)
  · exact continuous_reading G hb hK hs k
      (f := fun q s x => Ito.jac (cutField G t q) s x i i)
      (fun _ h => (h.field_regular t i).cont_space i)
  exact (((continuous_apply i).comp ((continuous_X k).comp continuous_snd)).continuousOn.div_const
    s).mul (continuous_reading G hb hK hs k (f := fun q => Ito.component (cutField G t q) i)
      (fun _ h => (h.field_regular t i).cont))

theorem continuous_error (hn : 0 < n) :
    ContinuousOn (fun ω : World N V E (2*n) => error G t ω.1 b n ω.2)
      (boundedWorld N V E K (2*n)) := by
  refine continuousOn_finsetSum (Ito.later n) fun j hj => ?_
  obtain ⟨hs,ht⟩ := Ito.time_mem hb hn hj
  have ha (s) (hs : s ∈ Ito.slab b) (k : ℕ) := continuous_reading (m := 2*n)
    G hb hK hs k (f := cutPressure G t) (fun _ h => (h.pressure_regular t).cont)
  refine ((((ha _ ht (j.val+1)).sub (ha _ hs j.val)).sub
    (continuousOn_const.mul (continuous_drift G t hb hK hs j.val))).sub
    (continuousOn_finsetSum univ fun i _ => ?_)).add
    (continuousOn_finsetSum univ fun i _ => ?_)
  · refine ((continuous_reading G hb hK hs j.val (f := fun q s x =>
      Ito.grad (cutPressure G t q) s x i) (fun _ h => (h.gradient_regular t i).cont)).sub
        (continuous_reading G hb hK hs j.val (f := fun q => Ito.component (cutField G t q) i)
          (fun _ h => (h.field_regular t i).cont))).mul ?_
    exact ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd)).continuousOn
  exact (continuous_reading G hb hK ht (j.val+1) (f := fun q => Ito.component (cutField G t q) i)
    (fun _ h => (h.field_regular t i).cont)).mul
      ((continuous_apply i).comp ((continuous_residual j).comp continuous_snd)).continuousOn

theorem measurable_restricted (hn : 0 < n) : Measurable (restricted G t b K n) := by
  refine measurable_of_restrict_of_restrict_compl (boundedWorld_measurable (K := K)) ?_ ?_
  · convert (continuous_error G t hb hK hn).domRestrict.measurable using 1
    funext ω
    exact Set.indicator_of_mem ω.property (fun z => error G t z.1 b n z.2)
  convert (measurable_const (a := (0:ℝ))) using 1
  funext ω
  exact Set.indicator_of_notMem ω.property (fun z => error G t z.1 b n z.2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
