module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
import Mathlib.Tactic.Positivity

/-! Restrict the causal expansion to the interval on which the jet
will be solved. Inputs beyond its right endpoint are set to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin (Stage Reads Admissible)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement Entry Recorded Active chain)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open Meet.Green (discount discount_pos)

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A} {Y : Measurement I ν U β q}
    {a n : ℕ}
variable {t : ℕ} {e : Record I q a}

def limit (t : ℕ) (z : ℕ → ∀ r, Word A r → ℝ) (i : ℕ) :=
  if i ≤ t then z i else 0

omit [Nonempty A] in
theorem limit_admissible {k o : ℕ} {d τ γ : ℝ} {z : ℕ → ∀ r, Word A r → ℝ}
    (hk : 1 ≤ k) (hτ : 0 ≤ τ)
    (hz : ∀ i ≤ t, Admissible β (q i) k d (τ*discount γ (i-o)) (z i)) (i : ℕ) :
    Admissible β (q i) k d (τ*discount γ (i-o)) (limit t z i) := by
  rw [limit]
  split
  · exact hz i ‹_›
  exact ⟨(Tier.zero_decays (p := q i) (d := d) hk).mono le_rfl le_rfl
    (mul_nonneg hτ (discount_pos _ _).le),fun _ _ _ => rfl,fun r => by simp [Spin.wordMean]⟩

def amount (Y : Measurement I ν U β q) (a n t : ℕ) (z : ℕ → ∀ r, Word A r → ℝ) :=
  Source.amount m n (fun i => Y.P (a+i)) (fun i => Y.low (a+i)) (fun i => Y.coef (a+i))
    (limit t z)

theorem Genuine.expansion (he : Genuine Y n e) (ht : t ≤ n)
    (hh : ∀ j, Homogeneous (chain q a j)) (h : ∀ j S x, 0 < entries (chain q a j) S x)
    (hs : ∀ j < t, U.push (chain q a j) = chain q a (j+1)) (z : ℕ → ∀ r, Word A r → ℝ) :
    Couple.Expansion hh h hs (fun i => e.data.Λ (i+1)) e.data.history.M e.data.history.L
      (fun i => summed (chain q a i) (z i)) (amount Y a n t z) (e.waves (limit t z)) := by
  obtain ⟨_,_,_,Z,hx⟩ := he.recorded.expansion
  obtain ⟨_,_,g,_,hw⟩ := he.active
  rw [hw]
  have hu := Source.after g (Λ := e.data.Λ) (M := e.data.history.M) (L := e.data.history.L)
    (Z := Z) (b := e.data.history.b) (W := e.data.history.W) hx (limit t z)
  refine ⟨fun i hi x => hu.first i (hi.trans_le ht) x,
    fun i j hj hij => hu.next i j (hj.trans_le ht) hij,fun i hi => ?_,
    fun i j hj hij => hu.step i j (hj.trans_le ht) hij⟩
  have hg := hu.start i (hi.trans ht)
  rw [show limit t z i = z i from ite_eq_left hi] at hg
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
