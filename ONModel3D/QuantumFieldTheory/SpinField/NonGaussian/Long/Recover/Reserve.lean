module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Loss

/-! Recover the two physical readings in units of the true magnetic box variance. Only the lengths of retained segments, excluding all gaps, occur in the reserve. -/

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

def expenseFactor (C c : ℝ) := C * ((box (17+1)).card * (1/c))

theorem expenseFactor_nonneg (hC : 0 < C) (hc : 0 < c) : 0 ≤ expenseFactor C c := by
  unfold expenseFactor
  positivity

def Recovered (z : Stage Λ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ ε : ℝ) :=
  z.loss ν ρ ≤ ENNReal.ofReal (ε*Margin.bulk ν z.s.v) * z.incomingMass

theorem Earlier.recover (hw : w.Earlier z) (hν : IsFreeBoundaryState betaChi ν)
    (hz : z.Priced ν ρ γ C d) (hk : 17 ≤ w.K)
    (hf : w.Full c) (hd : 2 ≤ d) (hr : 2^d*2^z.s.v ≤ (2:ℕ)^w.s.v)
    (hc : 0 < c) (hC : 0 < C)
    (hM : w.incomingMass ≤ ENNReal.ofReal ((2:ℝ)^(z.r*d)) * z.incomingMass)
    (he : expenseFactor C c * (2:ℝ)^((z.r-γ)*d) ≤ ε) :
    z.Recovered ν ρ ε := by
  have hp := hw.loss_price hν hz hk hf hd hr hc
  have hb := Margin.bulk_pos hν z.s.v
  have heq :
      ENNReal.ofReal (C*(2:ℝ)^(-γ*d)*Margin.bulk ν z.s.v) *
        ((box (17+1)).card * ENNReal.ofReal (1/c)) =
      ENNReal.ofReal (Margin.bulk ν z.s.v) *
        ENNReal.ofReal (expenseFactor C c * (2:ℝ)^(-γ*d)) := by
    rw [← ENNReal.ofReal_mul hb.le,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),expenseFactor]
    congr 1
    ring
  rw [heq,mul_assoc] at hp
  rw [Recovered,mul_comm ε,ENNReal.ofReal_mul hb.le,mul_assoc]
  refine hp.trans (mul_le_mul_right ?_ _)
  exact (History.absorb_reserve (expenseFactor_nonneg hC hc) le_rfl hM).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _)

theorem reserve {X : ℕ → ℝ} (hL : Admissible X η k₀ k J N l)
    (h₀ : 0 < k₀) (hk : 0 < k) (hr : 0 ≤ 1-τ/2)
    (hi : i < l.length) (hm : r ≤ i) (a : ↥Λ) (L : ℕ) (K δ : ℝ) :
    ∃ d ∈ Finset.Icc (r * min k₀ k) (r * max k₀ k),
      2^d * 2^l[i].v ≤ (2:ℕ)^l[i-r].v ∧
      (atIndex a L N K δ τ k₀ k J l (i-r) (by omega)).incomingMass ≤
        ENNReal.ofReal ((2:ℝ)^((1-τ/2)*d)) * (atIndex a L N K δ τ k₀ k J l i hi).incomingMass := by
  let H := retained law a L (2^N) (1-τ/2) K 3 δ k₀ k l
  have hM (t : ℕ) (ht : t < l.length) :
      ENNReal.ofReal ((2:ℝ)^(-(1-τ/2)*((l[t].v:ℝ)-l[t].u))) * H t ≤ H (t+1) :=
    reserve_mul_mass_le ht hr (((hL.valid _ (List.getElem_mem ht)).lt h₀ hk).le)
  obtain ⟨d,hd,hu,hp⟩ := History.lookback hL hM hi hm
  refine ⟨d,hd,hu,?_⟩
  rw [(at_mass ..).1,(at_mass ..).1]
  exact hp

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
