module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace.Convert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

/-! Fix the prefix width before taking the band limit. Its enlarged
sample window and the original normalizer can then be compared on
the same sequence of free boxes. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Current.Twist.Row.Aperture.Chosen (depth mark weight box_room box_in)

def Narrow (V : Annulus) : Prop :=
  ∃ i₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ i : ℕ, i₀ ≤ i →
    ∀ τ : Length.Band, (2:ℝ)^(i+k) * Thermal.m τ ≤ 1 → ∀ᶠ N in atTop,
      exposure τ (i+k) (strip (N := N) V (i+k) i) ≤ ENNReal.ofReal ε * capital τ (i+k)

theorem previous {γ : ℕ → ℝ} {u : ℕ → ℕ} {H : ℝ} (h : Plateau γ u H)
    {V : Annulus} (hn : Narrow V) : Delay.Prior (row h) V u := by
  intro ε he
  obtain ⟨C,hC,hc⟩ := budget V
  obtain ⟨i₀,hi₀⟩ := hn
  have hp := div_pos he hC
  obtain ⟨l,hl⟩ := hi₀ _ hp
  refine ⟨l,?_⟩
  have ht := h.short.const_mul ((2:ℝ)^(depth V+2))
  rw [mul_zero] at ht
  filter_upwards [h.large.eventually (eventually_ge_atTop (i₀+l)),
    ht.eventually_le_const one_pos] with n hu hs
  have hx := hl (l+depth V+2) (by omega) (u n-l) (by omega) (row h n)
  rw [← Nat.add_assoc,← Nat.add_assoc,Nat.sub_add_cancel (show l ≤ u n by omega)] at hx
  have hh : (2:ℝ)^(u n+depth V+2) * Thermal.m (row h n) ≤ 1 := by
    rw [Nat.add_assoc,pow_add,mul_comm ((2:ℝ)^(u n)),mul_assoc]
    exact hs
  filter_upwards [hx hh,eventually_ge_atTop ((V.C+2)*2^(u n))] with N hN hb
  simpa only [mul_div_cancel₀ _ hC.ne'] using hc (row h n) (u n) (u n-l) N hb _ hp hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
