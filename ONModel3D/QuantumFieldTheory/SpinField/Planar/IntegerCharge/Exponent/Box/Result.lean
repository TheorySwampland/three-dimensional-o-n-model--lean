module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.One
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Ready
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Two
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Cost

/-! Two independently sized boxes contribute one factor of their
volume for each label. The lower bound uses the two inner records,
while the pointwise upper bound is uniform over both widths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling Scaling.Collision Split Triple
open Fusion (Slope)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem lower (h : Magnetic ν S z μ Δ) (ρ : Slope) : Lower ρ ν := by
  intro H hH
  obtain ⟨K,hK,hr⟩ := ready h ρ H hH
  have ht := transfer ρ h.free hK
  exact two h.free hr ht (one h hr ht)

theorem upper (h : Magnetic ν S z μ Δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i k j : ℕ, i+8 ≤ j → k+8 ≤ j → ∀ s : Site, Span j s →
      sample ν i k s ≤ C * (vol i)^2 * (vol k)^2 * cost ν i k j := by
  obtain ⟨C,hC,hb⟩ := costs h
  have hp := zero_lt_one.trans_le hC
  refine ⟨343^4 * C,by positivity,?_⟩
  intro i k j hi hk s hs
  have sub : region i ⊆ box (4*2^i) :=
    Critical.Cut.box_subset (r := 5*2^i/2) (by omega)
  have hc := cost_pos h.free i k j
  calc
    sample ν i k s ≤
        ∑ _x ∈ region k, ∑ _t ∈ region k, ∑ _q ∈ region i, ∑ _w ∈ region i,
          C * cost ν i k j := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun t ht =>
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun w hw => ?_
      exact (hb i k j hi hk (x+s) (t+s) (remote hk hs hx) (remote hk hs ht)
        (close hx ht) q (sub hq) w (sub hw)).2.2.2
    _ = ((region i).card : ℝ)^2 * ((region k).card : ℝ)^2 * (C * cost ν i k j) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ (343 * vol i)^2 * (343 * vol k)^2 * (C * cost ν i k j) := by
      gcongr <;> exact card _
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
