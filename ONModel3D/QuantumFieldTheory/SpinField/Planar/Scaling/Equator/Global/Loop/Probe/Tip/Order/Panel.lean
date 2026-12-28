module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Order.Compare

/-! An ordered band gives one nonnegative majorant on the plane. It
can be reused at every radius and for every pair of finite windows that
share the prescribed local history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Anchor


structure Panel where
  active : Set ℂ
  lower : Set ℂ
  upper : Set ℂ
  time : ℂ → ℝ
  clock : Measurable time
  ha : Sweep.Window active
  hb : Sweep.Window lower
  hd : Sweep.Window upper
  ab : Disjoint active lower
  ad : Disjoint active upper
  bd : Disjoint lower upper

namespace Panel

variable (p : Panel) {S : Finset Sweep.Site → ℝ} {M : ℝ}
    {K J : Set ℂ} {z : ℂ}

def price (S : Finset Sweep.Site → ℝ) :=
  Arm.Buffer.price S p.active p.lower p.upper

def majorant (S : Finset Sweep.Site → ℝ) :=
  p.active.indicator (Order.fee (byTime p.time p.clock) S p.active p.lower p.upper)

theorem nonneg (hs : StripEntropy S M) (he : ExteriorMonotone S) (z : ℂ) :
    0 ≤ p.majorant S z := by
  rw [majorant]
  exact indicator_nonneg (fun _ _ =>
    Order.nonneg _ he hs.site p.ha p.hb p.hd p.ab p.ad p.bd _) _

theorem measurable (S : Finset Sweep.Site → ℝ) : Measurable (p.majorant S) :=
  (((Order.measurable (byTime p.time p.clock) S p.ha p.hb).stronglyMeasurable.integral_prod_left.measurable
    ).add (Order.measurable (byTime p.time p.clock).reverse S p.ha p.hd
      ).stronglyMeasurable.integral_prod_left.measurable).indicator p.ha.measurable

theorem bound (hm : SiteBound S M) (z : ℂ) :
    |p.majorant S z| ≤ M+M := by
  by_cases hz : z ∈ p.active
  · rw [majorant,indicator_of_mem hz,Order.fee]
    exact (abs_add_le _ _).trans (add_le_add
      (Repair.pressure_bound hm ..) (Repair.pressure_bound hm ..))
  rw [majorant,indicator_of_notMem hz,abs_zero]
  have h := (abs_nonneg _).trans (hm 0 ∅)
  exact add_nonneg h h

theorem integrable (hs : StripEntropy S M) : Integrable (p.majorant S) :=
  (Order.fee_integral _ hs p.ha p.hb p.hd p.ab p.ad).1.integrable_indicator p.ha.measurable

theorem total (hs : StripEntropy S M) : (∫ z, p.majorant S z) = p.price S := by
  rw [majorant,integral_indicator p.ha.measurable]
  exact (Order.fee_integral _ hs p.ha p.hb p.hd p.ab p.ad).2

def FitsAt (K : Set ℂ) (z : ℂ) : Prop :=
  Fits p.active p.lower p.upper K p.time z

theorem compare (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hk : Sweep.Window K) (hj : Sweep.Window J) (hz : z ∈ p.active)
    (hu : Untied p.active p.time z) (h : p.FitsAt K z) (h' : p.FitsAt J z) :
    Repair.pressure S K z - Repair.pressure S J z ≤ p.majorant S z := by
  rw [majorant,indicator_of_mem hz]
  exact Order.compare h h' hs he p.ha p.hb p.hd hk hj p.clock hu

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip
end
