module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Rule
import Mathlib.Tactic.Positivity

/-! Wash at each of the first K sites in a time
interval. The same spatial box and the same horizon K are used for
every subinterval. One additional horizon is enough for the final
volume cover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open Meet.Reading (record)
open Filter MeasureTheory Reference
open Real
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : ℕ → Letters A} {n K k M z J a : ℕ} {d x τ N C y v ε γ : ℝ}

open Recovery.Letter (Word)
open Carrier.Tier (Route)
open Reflect.Readout (Separated)
open Trace (Ready Fixed Leading Backed ReadLimit Inversion quota)

variable [Nonempty A] {ν : ProbabilityMeasure (SpinConfiguration 2)} {b m i j : ℕ}
    {r : Route A (Word A b)} {η κ α D c L : ℝ} {e : A ≃ A}

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem later_later (p : ℕ → Letters A) (i j : ℕ) :
    later (later p i) j = later p (i+j) := by
  funext k
  simp only [later,Nat.add_assoc]

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem later_zero (p : ℕ → Letters A) : later p 0 = p := by
  funext k
  simp only [later,Nat.zero_add]

private theorem shift {t : ℕ} (hi : i ≤ K) (ht : t < m) (hj : j ≤ t*K) :
    i+j+K ≤ (m+1)*K := by
  have h := Nat.mul_le_mul_right K (show t+1 ≤ m from ht)
  rw [Nat.add_mul,Nat.one_mul] at h ⊢
  omega

def Success (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : Route A (Word A b))
    (η κ α D : ℝ) (e : A ≃ A) (γ y v ε : ℝ) (M k a : ℕ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ K : ℕ, (K:ℝ) ≤ C*(1-log d) ∧
    ∀ p q : ℕ → Letters A,
      Available ν r η κ α D e K p q d (ε/40) ((quota M:ℝ)+1) →
      Available ν r η κ α D e K p q d (y/2) (5*(M:ℝ)) →
      (∀ i ≤ K, distance 2 a (p i) (q i) ≤ d) →
      (∀ i ≤ K, Cleared (p i) (q i) M d y v ε) →
      distance k 4 (p 0) (q 0) ≤ d^(exponent γ y/32)

set_option maxHeartbeats 500000 in
theorem success (g : Geometry γ y v) (h : Orders γ y M m ε)
    (hk : 2 ≤ k) (hM : 4*k+16 ≤ M)
    (hc : Covers ν r η κ α D y v ε M a) (hw : Wash ν e γ y v ε M m) :
    Success ν r η κ α D e γ y v ε M k a := by
  obtain ⟨C,hC,J,hc⟩ := hc
  have hC₀ := zero_lt_one.trans_le hC
  obtain ⟨B,H,hB,hsize⟩ := sizes hC J a g.positive
  have hstep := rounds (A := A) g h hC hB J
  have hdis := distance_bound (A := A) C J hk g.pos g.le hM
  refine ⟨((m:ℝ)+1)*C,by positivity,?_⟩
  filter_upwards [hc,hsize,hstep,hdis,hw B (hC.trans hB) H] with d hc' hs ht hd hv
  obtain ⟨n,K,hn,hn',hK,hcov⟩ := hc'
  have hh := hs n hn'
  refine ⟨(m+1)*K,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  intro p q hu hu' hnear hthin
  have covers (i : ℕ) (hi : i+K ≤ (m+1)*K) :
      Band (later p i) (later q i) n K M d y v ε C J ∧
      Whole (later p i) (later q i) n K M d C J :=
    hcov _ _ (hu.lead.interval hi) (hu.1.1.interval hi) fun j hj => hnear _ (by omega)
  have h₀ := (covers 0 (by rw [Nat.add_mul,Nat.one_mul]; omega)).2
  rw [later_zero,later_zero] at h₀
  refine hd p q n K h₀ fun i hi => ?_
  have room (j : ℕ) (hj : j ≤ m*K) : i+j ≤ (m+1)*K := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  refine hv (later p i) (later q i) n K (fun j hj => hu'.reads (room j hj)) hn hh.fits
    hh.cells hh.span (fun j hj => hh.moment (hnear _ (room j hj))) ?_
  intro t htm j hj
  have hroom := shift hi htm hj
  refine ht (later p i) (later q i) j n K ?_ (hthin (i+j) (by omega)) t htm
  rw [later_later,later_later]
  exact (covers _ hroom).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
