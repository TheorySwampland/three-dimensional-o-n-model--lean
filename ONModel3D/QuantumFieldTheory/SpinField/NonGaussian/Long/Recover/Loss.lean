module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Past

/-! Price every complete history in an earlier panel, then charge that panel once using the bounded overlap of the younger windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Relative.Probe (frame frame_inside frame_outside)
open Bridge.Prediction (observedSites mem_observedSites mem_region)
variable {y : ↥Λ} {T : Finset ↥Λ} {f : (↥Λ → ℝ) → ℝ≥0∞}
    {w : Stage Λ} {γ C K δ η τ : ℝ} {i d r N L k₀ k J : ℕ} {l : List Segment}

def expense (z : Stage Λ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (x : ↥Λ) := z.terminal x ((z.layer x).panel Λ) (Margin.fine ν ρ Λ x.val z.s.v)

def loss (z : Stage Λ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) :=
  ∑ t : ↥z.tiles, z.expense ν ρ (z.pick t)

def Priced (z : Stage Λ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ γ C : ℝ) (d : ℕ) :=
  ∀ x ∈ z.ends, Margin.Estimate ν ρ γ C d z.s.v x.val Λ

variable (hw : w.Earlier z) (hν : IsFreeBoundaryState betaChi ν)
    (hz : z.Priced ν ρ γ C d) (hk : 17 ≤ w.K)
    (hf : w.Full c) (hd : 2 ≤ d) (hr : 2^d*2^z.s.v ≤ (2:ℕ)^w.s.v)
include hw hν hz hk hf hd hr

theorem Earlier.pay (hx : x ∈ z.ends) (hy : y ∈ w.ends)
    (he : tile w.s.v x.val = tile w.s.v y.val) :
    z.expense ν ρ x ≤ ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*Margin.bulk ν z.s.v) *
       w.terminal y ((z.layer x).panel Λ) 1 := by
  have hu : 4*2^z.s.v ≤ (2:ℕ)^w.s.v :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd)).trans hr
  have ht : ∀ b ∈ (z.layer x).panel Λ, w.hit y b :=
    fun b hb => panel_hit hk (sub_panel he hu hb)
  refine (hw.terminal_le he _ _).trans (hw.order.compare Margin.measurable_fine ht ht _ ?_)
  intro q hq a
  exact (hz x hx).pay hν (intact_here (hf.panel y hy q hq).1 he hr) a

theorem Earlier.group (hc : 0 < c) (hy : y ∈ w.ends) :
    (∑ t ∈ z.descendants w y, z.expense ν ρ (z.pick t)) ≤
      ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*Margin.bulk ν z.s.v) *
        ((box (17+1)).card * (ENNReal.ofReal (1/c) * w.terminal y (w.parentSet y) 1)) := by
  have hu : 4*2^z.s.v ≤ (2:ℕ)^w.s.v :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd)).trans hr
  refine (Finset.sum_le_sum fun t ht =>
    hw.pay hν hz hk hf hd hr (pick_mem t) hy (Finset.mem_filter.mp ht).2).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  let H := fun b => ∑' u, w.atWord y u * Marked.read G 1 w.start b 1 u
  exact (cover hu y H).trans (mul_le_mul_right (hf.all_le hw.order hk hc hy) _)

theorem Earlier.loss_price (hc : 0 < c) :
    z.loss ν ρ ≤ (ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*Margin.bulk ν z.s.v) *
      ((box (17+1)).card * ENNReal.ofReal (1/c))) * w.incomingMass := by
  rw [loss,hw.partition,← hw.order.mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  simpa only [mul_assoc] using hw.group hν hz hk hf hd hr hc (pick_mem t)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
