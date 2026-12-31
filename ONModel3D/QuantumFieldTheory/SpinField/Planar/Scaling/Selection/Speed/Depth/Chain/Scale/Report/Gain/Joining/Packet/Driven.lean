module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Forced
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Forced
import Mathlib.Tactic.Positivity

/-! A source of order twice the target moment drives a tangent trajectory. The unforced estimate is applied once to each source, so the moment order never grows with time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Letter.Packet.Field
open Letter.Packet.Field.Annulus (plus cost_add)
open MeasureTheory
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped ENNReal

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {a : ℝ}
    {φ : Group3 →* Equiv.Perm A} {L : Module.End ℝ (Field 2 → A → ℝ)}
    {p : ℕ} {U V : Field 2 → A → ℝ}

variable {d C : ℝ}

def Damped (μ : FieldLaw 2) (a : ℝ) (φ : Group3 →* Equiv.Perm A)
    (L : Module.End ℝ (Field 2 → A → ℝ)) (p : ℕ) (d C : ℝ) : Prop :=
  ∀ V, Tangent μ a φ V → ∀ t : ℕ, lpNorm (Variation ((L^t) V)) p μ.toMeasure ≤
    C * Real.exp (-(d*t)) * lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure

theorem forced (hc : Contraction μ a φ L) (hd : Damped μ a φ L p d C) (hC : 1 ≤ C) (hp : 2 ≤ p)
    {r R : ℝ} (hr : 0 ≤ r) (hR : max (Real.exp (-d)) r < R) :
    ∀ (V Z : ℕ → Field 2 → A → ℝ) (M : ℝ), 0 ≤ M →
      Tangent μ a φ (V 0) → lpNorm (Variation (V 0)) ↑(2*p:ℕ) μ.toMeasure ≤ M →
      (∀ n, Tangent μ a φ (Z n)) →
      (∀ n, lpNorm (Variation (Z n)) ↑(2*p:ℕ) μ.toMeasure ≤ r^n * M) →
      (∀ n, V (n+1) = L (V n) + Z n) → ∀ n,
      lpNorm (Variation (V n)) p μ.toMeasure ≤ (C*(1+1/(R-Real.exp (-d)))) * (R^n*M) := by
  have hD (V) (hv : Tangent μ a φ V) (t : ℕ) :
      lpNorm (Variation ((L^t) V)) p μ.toMeasure ≤
        C * (Real.exp (-d)^t * lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure) := by
    simpa only [exp_pow,mul_assoc] using hd V hv t
  have hc' := zero_le_one.trans hC
  intro V Z M hM ht hv hz hu he n
  have ht' (j : ℕ) : Tangent μ a φ (V j) := by
    induction j with
    | zero => exact ht
    | succ j ih => rw [he]; exact plus (hc.update _ ih) (hz _)
  have h (m k : ℕ) :
      lpNorm (Variation ((L^k) (V m))) p μ.toMeasure ≤
        C * (((Real.exp (-d))^(k+m) +
          ∑ j ∈ Finset.range m, (Real.exp (-d))^(k+(m-1-j)) * r^j) * M) := by
    induction m generalizing k with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,add_zero]
      exact (hD _ ht k).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv (by positivity)) hc')
    | succ m ih =>
      rw [he,map_add]
      have hw := cost_add (hc.iterate (hc.update _ (ht' m)) k).1
        (hc.iterate (hz m) k).1 hp
      rw [← mul_apply_eq_comp,← pow_succ] at hw
      have hh := (hD _ (hz m) k).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hu m) (by positivity)) hc')
      refine (hw.trans (add_le_add (ih (k+1)) hh)).trans_eq ?_
      have hs : ∑ j ∈ Finset.range m, (Real.exp (-d))^(k+1+(m-1-j))*r^j =
          ∑ j ∈ Finset.range m, (Real.exp (-d))^(k+(m-j))*r^j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [show k+1+(m-1-j) = k+(m-j) by have := Finset.mem_range.mp hj; omega]
      rw [hs,Finset.sum_range_succ,Nat.succ_sub_one,Nat.sub_self,Nat.add_zero,
        show k+1+m = k+(m+1) by omega]
      ring
  have ht'' := h n 0
  simp only [pow_zero,one_apply_eq_self,zero_add] at ht''
  refine ht''.trans ?_
  have hh := within_rate (Real.exp_pos _).le hr hR n
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hM) hc').trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
