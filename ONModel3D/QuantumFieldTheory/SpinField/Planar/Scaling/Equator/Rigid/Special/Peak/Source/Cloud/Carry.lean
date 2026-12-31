module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Lift
import Mathlib.Tactic.Ring

/-! Transform both the centers and the source. The proof uses
the analytic table only at distinct points. Declaring the packet
zero on the exceptional planes gives the same integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical

variable {m n : ℕ} {δ R M : ℝ} {z : Config 2 m} {f : Point 2 → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} (A : Table u ν t X) (v : Fin m → Symbol)

variable {g : Point 2 → Point 2} {k f' : Point 2 → ℝ} {d : ℝ} {x : Config 2 n}
    {δ' R' M' : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

theorem clear_full (hz : Function.Injective z) (n : ℕ) :
    ∀ᵐ x : Config 2 n ∂volume, x ∈ clear z n := by
  have hp : ∀ᵐ x : Config 2 n ∂volume, ∀ i j, x i ≠ z j := by
    simp only [ae_all_iff]
    exact fun i j => Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure (Point 2))) i (z j)
  filter_upwards [hp, ae_injective_config n] with x hh hx
  exact Fin.append_injective_iff.mpr ⟨hz, hx, fun i j => Ne.symm (hh j i)⟩

def clean (z : Config 2 m) (f : Point 2 → ℝ) (x : Config 2 n) :=
  (clear z n).indicator (packet A v z f) x

theorem clean_eq (hz : Function.Injective z) (f : Point 2 → ℝ) (n : ℕ) :
    clean (n := n) A v z f =ᵐ[volume] packet A v z f := by
  filter_upwards [clear_full hz n] with x hx
  exact indicator_of_mem hx _

variable (hc : Paired A d g k) (hv : rank v ≤ 2) (h : Chart g k) (hz : ∀ i, 0 < k (z i))
    (hf : ∀ y, 0 < k y → f' (g y) = k y ^ (-d) * f y)

include hc hv h hz hf

theorem clean_scales (hx : ∀ i, 0 < k (x i)) :
    clean A v z f x = (∏ i, k (x i)^3) *
      (scales d k v z * clean A v (g ∘ z) f' (g ∘ x)) := by
  by_cases hh : x ∈ clear z n
  · simp only [clean, indicator_of_mem hh, indicator_of_mem ((h.clear hz hx).mpr hh), packet,
      external_scales A v hc hv hz hx hh]
    have he := factors hf hx
    calc
      _ = scales d k v z * external A v (g ∘ z) (g ∘ x) *
          ((∏ i, k (x i) ^ (3-d)) * ∏ i, f (x i)) := by ring
      _ = _ := by rw [he]; ring
  simp only [clean, indicator_of_notMem hh,
    indicator_of_notMem (mt (h.clear hz hx).mp hh), mul_zero]

variable (h₀ : Holes δ R M z f) (h₁ : Holes δ' R' M' (g ∘ z) f')
include h₀ h₁

theorem coefficient_scales (n : ℕ) :
    coefficient A v z f n = scales d k v z * coefficient A v (g ∘ z) f' n := by
  have he := clean_eq A v h₀.injective f n
  have he' := clean_eq A v h₁.injective f' n
  have hi := (packet_integrable A v h₀ n).congr he.symm
  have hj := (packet_integrable A v h₁ n).congr he'.symm
  have hv' := h.family (hj.const_mul (scales d k v z)) hi
    (fun x hx => clean_scales A v hc hv h hz hf hx)
  simp only [coefficient, ← integral_congr_ae he, ← integral_congr_ae he']
  rw [← hv', integral_const_mul, mul_div_assoc]

theorem value_scales :
    value A v z f = scales d k v z * value A v (g ∘ z) f' := by
  unfold value
  rw [← tsum_mul_left]
  exact tsum_congr (coefficient_scales A v hc hv h hz hf h₀ h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
