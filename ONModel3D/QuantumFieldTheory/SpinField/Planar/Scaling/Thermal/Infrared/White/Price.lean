module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Price.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price
import Mathlib.Tactic.Linarith

/-! # A row-independent excess moment for the white experiment

The regularity record need only reach the radius used by the current
experiment. Both the strip count and the trace cutoff are chosen
before the mesh index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White

open Critical NonGaussian Filter MeasureTheory
open Length.Return (Active)
open Collision (State)
open Planar.Recovery.Block.Compression (radius radius_grows width)
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White
open Stress.Fixed.Construction.Displacement.Report.White.Price
open Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection (Strip)
open Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection.Strip (traceCost)

variable {ν : ℕ → State} {a : ℕ → Spacing} {η L : ℝ}

namespace Price

theorem at_radius (ha : Vanishing a) (K : ℕ) (hK : 0 < K)
    (hg : ∀ A > (0:ℝ), ∀ᶠ i in atTop, ∀ R : ℕ, (R:ℝ) ≤ A * (a i).val⁻¹ →
      Charge.Regular (boxSum (ν i)) (3/2+η) L R) :
    ∀ᶠ i in atTop,
      Charge.Regular (boxSum (ν i)) (3/2+η) L (2*(3*radius K (a i))) := by
  have hp : (0:ℝ) < K := Nat.cast_pos.mpr hK
  filter_upwards [hg (48*K) (by positivity),ha.eventually_le_const zero_lt_one] with i hi hi'
  apply hi
  have h₀ : 0 < (a i).val := (a i).property
  have hb : 1 ≤ (a i).val⁻¹ := one_le_inv₀ h₀ |>.mpr hi'
  have hc := Nat.ceil_lt_add_one (inv_nonneg.mpr h₀.le)
  rw [Planar.Recovery.Block.Compression.radius,width,Planar.Recovery.Layer.radius]
  push_cast
  linarith only [mul_lt_mul_of_pos_left hc hp,mul_le_mul_of_nonneg_left hb hp.le]

end Price

theorem price (hν : ∀ i, Active (ν i)) (ha : Vanishing a)
    (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ A > (0:ℝ), ∀ᶠ i in atTop, ∀ R : ℕ, (R:ℝ) ≤ A * (a i).val⁻¹ →
      Charge.Regular (boxSum (ν i)) (3/2+η) L R) : Compression.Price ν a := by
  intro K hK T _
  obtain ⟨D,hD,hb⟩ := bubble_le hη hL
  obtain ⟨n,hn⟩ := exists_nat_ge (max 2 (2048 * D * T^4))
  obtain ⟨hn',hs⟩ := max_le_iff.mp hn
  have hl : 2 ≤ n := by exact_mod_cast hn'
  obtain ⟨N,hN⟩ := exists_nat_ge (4 * traceCost n T)
  let B := (2:ℝ)^N * 2
  have hB : 0 ≤ B := by unfold B; positivity
  let c := stripCost B (12*n+1)
  have hc : 0 ≤ c := stripCost_nonneg hB _
  have ht := (radius_grows hK).comp (Ratio.tendsto_atBot_of_vanishing ha)
  refine ⟨excess (12*n+1),c+1,excess_pos (by omega),le_add_of_nonneg_left hc,?_⟩
  filter_upwards [Price.at_radius ha K hK hg,ht.eventually_ge_atTop n] with i hi hr
  let r := radius K (a i)
  have hr' : n ≤ r := hr
  have ht' := hb (hν i) (2*(3*r)) (by omega) hi
  have hstrip {b : ℤ} {E : Finset Site} (he : E ⊆ band r)
      (ha' : ∀ x ∈ E, ((r/n:ℕ):ℤ) ≤ x 0-b ∧ x 0-b ≤ 2*((r/n:ℕ):ℤ)) :=
    Price.bound (T := T) (show Strip r n b E from ⟨hl,hr',he,ha'⟩)
      (hν i) hD.le ht' hs (N := N) (by linarith only [hN])
  obtain ⟨X,_,h₁,h₀⟩ := layers hl hr'
  refine (experiment (ν i) T r X).moment (by omega) hc ?_ ?_
  · rw [drive_start]
    exact Price.dominates h₀ (hν i) hB (fun _ _ => hstrip)
  · rw [drive_end]
    exact Price.dominates h₁ (hν i) hB (fun _ _ => hstrip)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White
end
