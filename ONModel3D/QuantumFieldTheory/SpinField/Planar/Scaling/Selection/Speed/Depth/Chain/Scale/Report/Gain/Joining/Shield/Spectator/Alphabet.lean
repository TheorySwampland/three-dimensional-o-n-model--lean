module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Response

/-! Restore the weight of the marks exactly once. The total variation estimate uses a single bounded exterior test, independently of the number of untreated sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Network MeasureTheory Filter NonGaussian
open Network.Eliminate.Wall (Test Outer)
open Network.Eliminate (low)
open QFTInfra.Foundation (Point)
open Acceleration.Support (Fiber)
open Zoom (signedMass Watches raw Signed bareCost)
open UniqueCFT.Report (Law)
open Recovery.Strong.Magnetic (info)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open scoped Topology Classical

namespace Stage

variable {ν : Collision.State} {Q μ : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (Network.Eliminate.low Q Δ d)]
    {e : OrthonormalBasis κ ℝ (Network.Eliminate.low Q Δ d)}
    {F : ∀ j, κ → Network.Eliminate.Wall.Test j} {G : ℕ → κ → Outer} {R : Spacing} {B : ℕ}
    {hν : IsFreeBoundaryState betaChi ν} {Φ : Flow.Frame κ} {m : Flow.Family → ℝ}
    {a : Stage hν e F G Φ R B m}
    {S : LatticeFamily} {hS : IsRawField S} {z : Spacing → Spacing}
    {O : Set (Point 2)} {u r α c : ℝ} {X V : Finset Site}
    {A : Type} [Fintype A] {P : Reference.Sensor (Field 2) A}
    {w : Fiber Φ u r X} {v : Field 2 → ℝ}

variable {p : (↥V → A) → ℝ}

theorem Reads.low (h : a.Reads hS z O P μ α w p) (hh : a.Priced α c) :
    ∃ v, Measurable v ∧ (∀ ω, |v ω| ≤ Real.exp (c * Frontier.Letter.Pairing.complexity w.val)) ∧
      ∀ x, p x = signedMass P μ V v x := by
  obtain ⟨v,hv,he⟩ := h
  have hn := pow_nonneg hh.positive.le (Flow.count w.val.2)
  refine ⟨fun ω => α ^ Flow.count w.val.2 * v ω,hv.1.const_mul _,fun ω => ?_,fun x => ?_⟩
  · rw [abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (hv.2.1 ω) hn).trans (hh.low w.val)
  rw [he,signedMass,signedMass,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => mul_left_comm _ _ _)

theorem Reads.high (h : a.Reads hS z O P μ α w p) (hh : a.Priced α c)
    (ho : Watches P V O) : ∑ x, |p x| ≤ bareCost Φ w.val := by
  obtain ⟨v,hv,he⟩ := h
  have hn := pow_nonneg hh.positive.le (Flow.count w.val.2)
  simp only [he,abs_mul,abs_of_nonneg hn,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (Zoom.CylinderBound.total P hv.2.2.1 (integrable hv) ho) hn).trans (hh.high w.val)

attribute [local instance 2000] Frontier.Letter.Physical.indexDecidable
  Frontier.Letter.Physical.stopDecidable

theorem Priced.alphabet [Nonempty A] {k : ℕ} {L : Experiment.Layout k}
    {I : Finset L.Index} (hh : a.Priced α c) (hS : IsRawField S)
    (ht : Tendsto (fun n => law ν S z (spacing (a.clock n))) atTop (𝓝 μ))
    (hm : m empty = 1) (O : Finset ↥I → Set (Point 2))
    (ho : ∀ J, Watches P (raw I J) (O J)) (u r : ℝ) (X : Finset Site) :
    ∃ p : ∀ J : Finset ↥I, Fiber Φ u r X → (↥(raw I J) → A) → ℝ,
      Signed P μ c p ∧ ∀ J w, a.Reads hS z (O J) P μ α w (p J w) := by
  choose p hp he using fun J => a.sample hS ht (ho J) α u r X
  exact ⟨p,⟨hp,fun J w => (he J w).high hh (ho J),fun J w => (he J w).low hh,
    fun w hw => (he ∅ w).origin hw hm⟩,he⟩

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
