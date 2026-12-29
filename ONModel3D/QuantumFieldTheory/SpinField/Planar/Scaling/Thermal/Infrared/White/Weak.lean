module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Weak.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Integer
import Mathlib.Tactic.Ring

/-! Uniform second moments for the moving white panels. A fixed enlargement
of the mesh uses only the finite susceptibility record at its outer diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White

open Critical NonGaussian NonGaussian.Pairing MeasureTheory Filter
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White
open Length.Return (Active)
open Collision (State)

open Planar.Recovery.Block.Compression (radius radius_pos width)
open Planar.Recovery.Block.Unit (radius_bounds)
open StatisticalMechanics.PhaseDiagram

variable {ν : ℕ → State} {a : ℕ → Spacing} {η L D : ℝ}

theorem weak_of_bubble (hν : ∀ i, Active (ν i)) (hD : 0 < D)
    (hb : ∀ K : ℕ, 0 < K → ∀ᶠ i : ℕ in atTop,
      let R := 2*(3*radius K (a i))
      (∑ x ∈ box R, twoPoint (ν i) x ^ 2) ≤
        D * (boxSum (ν i) R ^ 2 / (R:ℝ)^3)) : Compression.Weak ν a := by
  intro K hK T hT
  obtain ⟨b,hb₀,hb₁,hs⟩ := Stress.Fixed.Construction.Displacement.Report.White.Weak.choose hT (by positivity : 0 < Real.sqrt (4*D))
  exact ⟨b,2,hb₀,hb₁,zero_le_two,(hb K hK).mono fun i hi =>
    Weak.second (hν i) (radius_pos hK (a i)) hD.le hi hs⟩

private theorem annulus_width (K : ℕ) {b : Spacing} (hb : b.val ≤ 1) :
    ((2*(3*radius K b) : ℕ):ℝ) ≤ 48*K*b.val⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ b.property,radius,width]
  push_cast
  exact (le_of_eq (by ring : 2*(3*(4*((K:ℝ)*Planar.Recovery.Layer.radius b)))*b.val =
      24*K*(b.val * Planar.Recovery.Layer.radius b))).trans
    ((mul_le_mul_of_nonneg_left (radius_bounds b hb).2 (by positivity)).trans_eq (by ring))

theorem weak (hν : ∀ i, Active (ν i)) (ha : Vanishing a)
    (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ A : ℝ, 0 < A → ∀ᶠ i : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ A*(a i).val⁻¹ →
      Charge.Regular (boxSum (ν i)) (3/2+η) L r) :
    Compression.Weak ν a := by
  obtain ⟨D,hD,hh⟩ := bubble_le hη hL
  refine weak_of_bubble hν hD (fun K hK => ?_)
  filter_upwards [ha.eventually_le_const zero_lt_one,hg (48*K) (by positivity)] with i hi h
  have hr := radius_pos hK (a i)
  exact hh (hν i) _ (by omega) (h _ (annulus_width K hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White
end
