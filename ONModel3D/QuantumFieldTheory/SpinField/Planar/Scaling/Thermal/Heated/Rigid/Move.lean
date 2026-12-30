module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Joint

/-! Move one endpoint of a magnetic dipole and average over a box at
the opposite end. The only local reading required on the right is
that of the dipole joining the old and new positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Stress Stress.Fixed
open Detect (Row)
open Heat (cosine)
open Heat.Angle (placement)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level)

private theorem square_split {X Y Z : ℝ} (hX : 0 ≤ X) (h : X ≤ 2*Y + Z) :
    X^2 ≤ 8 * Y^2 + 2 * Z^2 := by
  exact (pow_le_pow_left₀ hX h 2).trans (by nlinarith only [sq_nonneg (2*Y-Z)])

theorem move_square : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ (β : ℝ) (ν : Collision.State), Row β ν →
    ∀ (R r : ℕ) (N : ℝ), 0 < R → 2 ≤ r → (2*r:ℝ) * m β ≤ 1 → 0 ≤ N →
    ∀ p : Charge Site, 0 < readCharge ν p → Reader β R (outer ν p) →
    Bounded β (outer ν p) R N → ∀ u v : Site, Windows R r u v →
    ∀ x ∈ box r, ∀ y ∈ box r,
      (∑ i : ↥(box r), |cross ν p (dipole (u+x) (v+i.val)) (dipole (u+y) (v+i.val))|)^2 ≤
        A * outer ν p (cosine (dipole (u+x) (u+y))) * pairCost β r x y * N *
          ((box r).card * level β r ^ 2)^2 +
        B * ((box r).card * N * pairCost β r x y * reach β r ^ 4)^2 := by
  obtain ⟨C,hC,hc⟩ := product_bound
  obtain ⟨M,hM,he⟩ := expect_bound
  obtain ⟨D,hD,hd⟩ := near_placement
  refine ⟨8*D,2*(4*M*C^4)^2,by positivity,by positivity,?_⟩
  intro β ν hν R r N hR hr hm hN p hp hl hb u v hw x hx y hy
  have h := sum_le_sum (s := univ) fun (i : ↥(box r)) _ =>
    move_one hc hC hν hR hN hl hb (zero_le_one.trans hM) (he β ν hν R hR)
      hw hx hy i.property
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h
  refine (square_split (sum_nonneg fun _ _ => abs_nonneg _) h).trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left
      (hd β ν hν R r N hR hr hm hN p hp hl hb u v hw x hx y hy)
      (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
    ring
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
