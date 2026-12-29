module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Scalar

/-! Estimate a pair of summands in the second coefficient.
The weights on zero cells drop out before using separation. The factors
of the magnetic unit cancel before taking the spatial sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

variable {I J E F : Type} [Fintype I] [Fintype J]

namespace Layout
variable {X : Layout I E} {Y : Layout J F}

def index (I J : Type) [Fintype I] [Fintype J] (D : ℝ) :=
  rate (Fintype.card J * 2) D ^ 2 * rate (order I J) D

theorem index_nonneg (I J : Type) [Fintype I] [Fintype J] (hd : 1 ≤ D) :
    0 ≤ index I J D := mul_nonneg (sq_nonneg _) (rate_nonneg _ hd)

def term (ν : Collision.State) (X : Layout I E) (Y : Layout J F)
    (s : Bool) (i : E) (a b : F) := scalar ν X Y s i a b • X.sample Y s i a b

omit [Fintype I] in
private theorem nonzero {s : Bool} {i : E} {a b : F} (h : scalar ν X Y s i a b ≠ 0) :
    X.weight i ≠ 0 ∧ Y.weight a ≠ 0 ∧ Y.weight b ≠ 0 := by
  simp only [scalar,mark,ne_eq,mul_eq_zero,not_or] at h
  exact ⟨h.1,h.2.1⟩

theorem product (hν : Active ν) (hz : 0 ≤ z)
    (hX : X.Ready ν z D 1) (hY : Y.Ready ν z D 2)
    (hf : Apart ν z D X.domain Y.domain)
    (s : Bool) (i j : E) (a b c d : F) :
    expectation ν (term ν X Y s i a b * term ν X Y s j c d) ≤
      index I J D * (X.cost i * X.cost j * X.single i j) *
        (Y.unit a b s * Y.unit c d s * Y.twice a b c d s) := by
  rw [term,term,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc]
  have ht := index_nonneg I J hX.slots.one
  have hc₁ := hX.nonneg i
  have hc₂ := hX.nonneg j
  have ha₁ := hY.unit_nonneg a b s
  have ha₂ := hY.unit_nonneg c d s
  have hs := hX.single_nonneg i j
  have hu := hY.twice_nonneg a b c d s
  by_cases he : scalar ν X Y s i a b * scalar ν X Y s j c d = 0
  · rw [he,zero_mul]
    positivity
  obtain ⟨hi,ha,hb⟩ := nonzero (left_ne_zero_of_mul he)
  obtain ⟨hj,hc,hd⟩ := nonzero (right_ne_zero_of_mul he)
  have hv := sample_bound hν hz hX hY hf hi hj ha hb hc hd s
  have hs₁ := scalar_nonneg hν hX hY s i a b
  have hs₂ := scalar_nonneg hν hX hY s j c d
  have hr := rate_nonneg (Fintype.card J * 2) hX.slots.one
  have he' := mul_le_mul (scalar_bound hν hz hX hY s i a b)
    (scalar_bound hν hz hX hY s j c d) hs₂ (by positivity)
  let R := rate (Fintype.card J * 2) D
  let W := X.cost i * (R * Y.unit a b s) * (X.cost j * (R * Y.unit c d s))
  have hn : 0 ≤ W := by unfold W R; positivity
  have hw : scalar ν X Y s i a b * scalar ν X Y s j c d ≤ W * z^(order I J) := by
    refine he'.trans_eq ?_
    rw [show order I J = width I J + width I J by unfold order width; omega,pow_add]
    unfold W R
    ring
  rcases le_total 0 (expectation ν (X.sample Y s i a b * X.sample Y s j c d)) with hp|hp
  · refine (mul_le_mul_of_nonneg_right hw hp).trans ?_
    rw [mul_assoc W]
    refine (mul_le_mul_of_nonneg_left hv hn).trans_eq ?_
    unfold W R index
    ring
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs₁ hs₂) hp).trans (by positivity)

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
