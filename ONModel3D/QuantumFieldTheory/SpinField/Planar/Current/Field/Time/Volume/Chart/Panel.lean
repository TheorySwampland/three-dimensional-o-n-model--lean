module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Mean
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Comparison with the terminal window at every incoming site.
The proof permits a zero incoming row and never divides by it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart

open MeasureTheory NonGaussian Twist.Row
open Bridge.Prediction (mem_region)
open Relative.Probe (frame frame_span frame_inside)
open Retain (Arrival Mean Panel)
open Retain.Calm (Indexed domain Comparable response_state)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {S : Arrival} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {k : ℕ} {δ d : ℝ}

theorem panel (hi : Indexed S) (hc : Comparable ν S k)
    (hu : Retain.Weak.Interior ν (Retain.Calm.state S S.q) (frame S.o k) δ)
    (hf : ∀ x ∈ frame S.o k, S.q (S.P x) = 1) :
    Panel ν k S.graph S.q S.loc (S.panel k) := by
  have hq (i : S.I) (h : i ∈ S.panel k) : S.q i = 1 := by
    simpa only [hi i] using hf _ (Arrival.mem_panel.mp h)
  have he (i : S.I) (h : i ∈ S.panel k) (j : S.I) (h' : j ∈ S.panel k) :
      Bridge.response S.graph S.q i j = (Retain.Calm.state S S.q).pair (S.loc i) (S.loc j) := by
    rw [response_state hi, hq i h, hq j h', Real.sqrt_one, one_mul, one_mul]
  refine ⟨hi.injective.injOn, fun _ h _ h' =>
    frame_span (Arrival.mem_panel.mp h') (Arrival.mem_panel.mp h), hq, ?_, ?_⟩
  · intro i h j h'
    rw [he i h j h']
    exact hu.lower _ (Arrival.mem_panel.mp h) _ (Arrival.mem_panel.mp h')
  intro i h j h'
  rw [he i h j h']
  exact hc.pair le_rfl _ (Arrival.mem_panel.mp h) _ (Arrival.mem_panel.mp h')

theorem row_bound (hd : 0 < d) (hm : Mean ν d k) (hi : Indexed S)
    (hs : frame S.o k ⊆ domain S) (hp : Panel ν k S.graph S.q S.loc (S.panel k))
    {T : Finset Site} (ht : T ⊆ frame S.o k) (hn : (2^k)^3 ≤ T.card) :
    S.row k ≤ d⁻¹ * ∑ x ∈ T, Bridge.response S.graph S.q S.a (S.P x) := by
  have hinj : Set.InjOn S.P T :=
    fun _ hx _ hy e => (hi.right (hs (ht hx))).symm.trans
      ((congrArg S.loc e).trans (hi.right (hs (ht hy))))
  have hy : T.image S.P ⊆ S.panel k := by
    intro i hx0
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx0
    rw [Arrival.mem_panel, hi.right (hs (ht hx))]
    exact ht hx
  have hk := hm.tile hd hp hy (by rwa [Finset.card_image_of_injOn hinj]) S.a
  rw [Finset.sum_image hinj] at hk
  exact (le_inv_mul_iff₀ hd).mpr hk

theorem box_bound (hd : 0 < d) (hm : Mean ν d k) (hi : Indexed S)
    (hs : frame S.o k ⊆ domain S) (hp : Panel ν k S.graph S.q S.loc (S.panel k))
    (ho : S.o = 0) :
    S.row k ≤ d⁻¹ * ∑ x ∈ box (3*2^k), Bridge.response S.graph S.q S.a (S.P x) := by
  refine row_bound hd hm hi hs hp ?_ ?_
  · intro x hx
    apply frame_inside
    rw [mem_region, ho, sub_zero]
    exact Critical.Cut.box_subset (by omega) hx
  rw [box_card]
  exact Nat.pow_le_pow_left (by omega) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart
