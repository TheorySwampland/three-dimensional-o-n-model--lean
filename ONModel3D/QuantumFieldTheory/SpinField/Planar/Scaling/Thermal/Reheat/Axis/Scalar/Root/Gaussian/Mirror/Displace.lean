module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Shift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Shift

/-! The displacement of an array with its undisplaced sum removed.
Only the first moments and the second differences are left, so the
mirror seminorm decays with more than three powers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Displacement (InBox remainder cost first_support decompose)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation (incr)

variable (b : Length.Band) {r s : ℕ}

theorem displacement_le {W : Site → Observable}
    (hW : ∀ u ∈ box r, InBox (XY.freeState b) r (W u)) (hr : 0 < r) (hs : 8*r ≤ s) :
    mirror (XY.freeState b) (shiftSum r W - total r W) s ≤
      cost / s * (∑ i : Fin 3, mirror (XY.freeState b) (first r W i) (s/2)) +
      cost * ((r:ℝ) / s)^2 * ∑ u ∈ box r, mirror (XY.freeState b) (W u) (s/2) := by
  have h₁ (i) (_ : i ∈ Finset.univ) : InBox (XY.freeState b) s
      (incr (Displacement.step i) (first r W i)) :=
    (difference_inBox b (first_support hW i) i).enlarge (show r+1 ≤ s by omega)
  have h₂ (u) (hu : u ∈ box r) : InBox (XY.freeState b) s (remainder u (W u)) :=
    (remainder_inBox b (hW u hu) hr hu).enlarge (show r+r ≤ s by omega)
  rw [decompose,add_assoc,add_sub_cancel_left,Finset.mul_sum,Finset.mul_sum]
  refine (add_le b (InBox.sum h₁) (InBox.sum h₂)).trans (add_le_add ?_ ?_)
  · exact (sum_le b h₁).trans (Finset.sum_le_sum fun i _ =>
      first_le b (first_support hW i) hr hs i)
  · exact (sum_le b h₂).trans (Finset.sum_le_sum fun u hu => error_le b (hW u hu) hr hs hu)

/-- The displaced part of the change of net, uniformly in the row. -/
theorem displacement (d : Design) {R k : ℕ} {θ ε C : ℝ} (ho : OddGain R k θ ε C)
    (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ γ H : ℝ, 0 < γ ∧ 0 < H ∧ ∀ {a : Spacing} {j : ℕ} {N : Nets}, d.Pair a j N →
      ∀ (b : Length.Band) (c : Part) (s : ℕ), R ≤ 2*N.reach → 8*(2*N.reach) ≤ s →
        k*(2*N.reach) ≤ s/2 → (s:ℝ) * m b ≤ θ →
        mirror (XY.freeState b) (shiftSum (2*N.reach) (d.increment N b c) -
          total (2*N.reach) (d.increment N b c)) s ≤
            H * ((Design.span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^27) *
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
  intro a j N hp b c s hR hs hk hm
  let r := 2*N.reach
  let L := (Design.span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^27
  have hspan := Design.span_pos a (j+1)
  have ht := zero_lt_one.trans_le (d.trim_one (j+1))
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
