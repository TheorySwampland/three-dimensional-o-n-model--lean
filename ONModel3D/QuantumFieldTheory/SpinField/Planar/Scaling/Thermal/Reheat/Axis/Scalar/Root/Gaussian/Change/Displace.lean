module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Displace
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Shift

/-! The displaced part of the change between any two adjacent nets decays
with more than three powers in the mirror seminorm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Displacement (InBox remainder cost first_support decompose)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation (incr)

/-- The displaced part of the change between adjacent nets, uniformly in
the row. -/
theorem linked (d : Design) {R k : ℕ} {θ ε C : ℝ} (ho : OddGain R k θ ε C)
    (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ γ H : ℝ, 0 < γ ∧ 0 < H ∧ ∀ {v : ℕ → ℝ} {l p : ℕ} {N : Nets}, d.Link v l p N →
      ∀ (b : Length.Band) (c : Part) (s : ℕ), R ≤ 2*N.reach → 8*(2*N.reach) ≤ s →
        k*(2*N.reach) ≤ s/2 → (s:ℝ) * m b ≤ θ →
        mirror (XY.freeState b) (shiftSum (2*N.reach) (d.increment N b c) -
          total (2*N.reach) (d.increment N b c)) s ≤
            H * ((Mesh.length v p)⁻¹ ^ 3 * Mesh.depth d.A (v p)^27) *
              ((↑(2*N.reach : ℕ) : ℝ) / s) ^ (3+γ) := by
  obtain ⟨δ,K,hδ,_,hK,h⟩ := Contact.Neutral.decay
  have hc : 0 < cost := Displacement.cost_pos
  have hd := zero_le_one.trans hδ.le
  have hK' := zero_lt_one.trans_le hK
  have h₄ := d.arrayCost_pos 4
  have h₆ := d.arrayCost_pos 6
  let A := 3 * cost * C * 3^(2+ε) * d.arrayCost 6
  let B := cost * K * 2^δ * 3^δ * d.arrayCost 4
  refine ⟨min ε (δ-1),A+B,lt_min hε (sub_pos.mpr hδ),by unfold A B; positivity,?_⟩
  intro v l p N hp b c s hR hs hk hm
  let r := 2*N.reach
  let L := (Mesh.length v p)⁻¹ ^ 3 * Mesh.depth d.A (v p)^27
  have hspan := hp.length_pos
  have ht := zero_lt_one.trans_le hp.depth_one
  have hL : 0 < L := by unfold L; positivity
  have hr : 1 ≤ r := by have := hp.reach_pos; unfold r; omega
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hx : 0 < (r:ℝ)/s := by positivity
  have hx' : (r:ℝ)/s ≤ 1 := (div_le_one hs₀).mpr (Nat.cast_le.mpr (by omega))
  have hv := hp.increment_bound b c (by decide : 1 ≤ 6)
  have hm' : ((s/2 : ℕ):ℝ) * m b ≤ θ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self s 2))
      (m_nonneg (Length.in_band b.property))).trans hm
  have h₁ := first_part b ho hε hC hv (by positivity) hr hR (by omega) hk hm'
  have h₂ := second_part b h hd hK'.le hv (hp.sum_cost b c (Or.inl rfl))
    (by positivity) hr hs
  have hW (u : Site) (hu : u ∈ box r) : InBox (XY.freeState b) r (d.increment N b c u) :=
    inBox b (hv.localize u hu).continuous (hv.localize u hu).support
  have hsum := displacement_le b hW hr hs
  have hu₁ := Real.rpow_le_rpow_of_exponent_ge hx hx'
    (show 3 + min ε (δ-1) ≤ 3+ε from add_le_add_right (min_le_left _ _) _)
  have hu₂ := Real.rpow_le_rpow_of_exponent_ge hx hx'
    (show 3 + min ε (δ-1) ≤ 2+δ by linarith only [min_le_right ε (δ-1)])
  have hA : 0 ≤ A*L := by unfold A; positivity
  have hB : 0 ≤ B*L := by unfold B; positivity
  have h₁' := h₁.trans_eq (show _ = A*L * ((r:ℝ)/s)^(3+ε) by unfold A L; ring)
  have h₂' := h₂.trans_eq (show _ = B*L * ((r:ℝ)/s)^(2+δ) by unfold B L; ring)
  have h₃ := h₁'.trans (mul_le_mul_of_nonneg_left hu₁ hA)
  have h₅ := h₂'.trans (mul_le_mul_of_nonneg_left hu₂ hB)
  change _ ≤ (A+B) * L * ((r:ℝ)/s)^(3 + min ε (δ-1))
  linarith only [hsum,h₃,h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
