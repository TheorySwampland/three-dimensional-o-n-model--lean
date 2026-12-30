module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow

/-! Finite trials pass to the stationary law using a strict event and
entrywise convergence. Each support is fixed before taking the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference Carrier Reflect
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

namespace Passage

variable {A : Type} [Nonempty A] {ι : Type*} {l : Filter ι}
    {f : ι → ∀ s, Word A s → ℝ} {g : ∀ s, Word A s → ℝ}
    {a m r n R : ℕ}

theorem window (hf : ∀ s y, Tendsto (fun i => f i s y) l (𝓝 (g s y))) (a n : ℕ) (x : Word A R) :
    Tendsto (fun i => windowField (f i) a n x) l (𝓝 (windowField g a n x)) := by
  unfold windowField partialField
  exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => hf _ _

variable [Fintype A] [MeasurableSpace A]
    {p : ι → Letters A} {q : Letters A} {D E D' : ℝ}

omit [Nonempty A] in
theorem slack (hp : Words l p q) (hq : ∀ V x, 0 < entries q V x) (hd : D < D') (s : ℕ) :
    ∀ᶠ i in l, ∀ y, D * entries q (box s) y < D' * entries (p i) (box s) y :=
  eventually_all.mpr fun y => ((hp (box s) y).const_mul D').eventually_const_lt
    (mul_lt_mul_of_pos_right hd (hq _ _))

theorem localRows (hp : Words l p q) (hq : ∀ V x, 0 < entries q V x) (hd : D < D')
    {ξ : Word A R → Word A R → ℝ} (h : LocalRows q m n D ξ) :
    ∀ᶠ i in l, LocalRows (p i) m n D' ξ := by
  filter_upwards [slack hp hq hd m] with i hi z hz y
  exact (h z hz y).trans (hi y).le

theorem strict (hp : Words l p q) (hq : ∀ V x, 0 < entries q V x)
    (hf : ∀ s y, Tendsto (fun i => f i s y) l (𝓝 (g s y))) (a n R : ℕ) (E : ℝ) :
    ∀ᶠ i in l, ∀ x z : Word A R,
      E < windowField g a n x - windowField g a n z -
        Real.log (entries q (box R) x / entries q (box R) z) →
      E < windowField (f i) a n x - windowField (f i) a n z -
        Real.log (entries (p i) (box R) x / entries (p i) (box R) z) := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun z => ?_
  have ht := (hp (box R) x).div (hp (box R) z) (hq (box R) z).ne'
  have hl := (Real.continuousAt_log (div_pos (hq (box R) x) (hq (box R) z)).ne').tendsto.comp ht
  have hw := ((window hf a n x).sub (window hf a n z)).sub hl
  by_cases he : E < windowField g a n x - windowField g a n z -
      Real.log (entries q (box R) x / entries q (box R) z)
  · exact (hw.eventually_const_lt he).mono fun _ h _ => h
  exact .of_forall fun _ h => (he h).elim

/-- Transfer a matching-pair trial without any loss in its rate. The
probability of the first endpoint is controlled on the small words alone. -/
theorem trial [l.NeBot] (hp : Words l p q) (hq : ∀ V x, 0 < entries q V x)
    (hf : ∀ s y, Tendsto (fun i => f i s y) l (𝓝 (g s y)))
    (h : ∀ᶠ i in l, Trial (p i) (f i) a m r n R E) :
    Trial q g a m r n R E := by
  intro D hD ξ hξ he hz hy

  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] D) (𝓝 D) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (ht.mul_const E)
  filter_upwards [self_mem_nhdsWithin] with t hdt
  change D < t at hdt
  obtain ⟨i,hi,h₁,h₂,h₃⟩ := (h.and ((slack hp hq hdt R).and
    ((localRows hp hq hdt hy).and (strict hp hq hf a n R E)))).exists
  refine le_trans ?_ (hi t (hD.trans hdt.le) ξ hξ he (fun z => (hz z).trans (h₁ z).le) h₂)
  exact pairCost_le hξ fun x z _ => h₃ x z

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
