module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Volume

/-!
# Integrated charge for a single nearby spectator

After multiplying by the magnetic power of the physical half-width,
both the direct and the remaining contractions have a cubic volume
bound at any observation radius at least as large as that half-width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Slice
variable {n : ℕ} {p d A : ℝ} {L : Set (Config 2 (n+1))}

def NearLeg (r : ℝ) (Y : Config 2 (n+1)) : Prop := ∃ i : Fin n, ‖Y i.succ - Y 0‖ ≤ r

namespace Leg

def region (L : Set (Config 2 (n+1))) (r : ℝ) (k : Fin n) : Set (Config 2 (n+1)) :=
  {Y ∈ L | ‖Fin.tail Y k - Y 0‖ ≤ r}

theorem measurable_region (hL : IsCompact L) (r : ℝ) (k : Fin n) :
    MeasurableSet (region L r k) :=
  hL.measurableSet.inter
    (measurableSet_le ((measurable_pi_apply k.succ).sub (measurable_pi_apply 0)).norm
      measurable_const)

theorem region_sub (L : Set (Config 2 (n+1))) (r : ℝ) (k : Fin n) : region L r k ⊆ L :=
  fun _ hY => hY.1

theorem density_nonneg (p : ℝ) (v : Point 2) (Y : Config 2 (n+1)) : 0 ≤ density p v Y :=
  add_nonneg (TwoPointRow.product_nonneg p v Y) (mul_nonneg (by positivity)
    (tailWeight_nonneg _ _))

theorem density_integrable (hp : 0 < p) (hp' : p < 3) (hL : IsCompact L) (v : Point 2) :
    IntegrableOn (density p v) L :=
  ((twoVertex_integrable hp hp' v n).integrableOn_isCompact hL).add
    ((tailWeight_integrable hp hp' hL).const_mul _)

theorem tail_weight_ball (hp : 0 < p) (hp' : p < 3) (hL : IsCompact L) :
    ∃ E : ℝ, 0 < E ∧ ∀ r : ℝ, 0 < r → ∀ k : Fin n,
      (∫ Y in region L r k, tailWeight p (Fin.tail Y)) ≤ E * r ^ 3 := by
  obtain ⟨R,hR,hr⟩ := hL.isBounded.exists_pos_norm_le
  let E := volume.real (Metric.closedBall (0 : Point 2) 1) *
    (∫ y in Metric.closedBall (0 : Config 2 n) R, tailWeight p y)
  refine ⟨|E|+1, by positivity, ?_⟩
  intro r hr' k
  have hb : region L r k ⊆ centered R r k := by
    intro Y hY
    refine ⟨(pi_norm_le_iff_of_nonneg hR.le).mpr fun j =>
      (norm_le_pi_norm Y j.succ).trans (hr Y hY.1), ?_⟩
    rw [norm_sub_rev]
    exact hY.2
  refine (integral_mono_measure (Measure.restrict_mono hb le_rfl)
    (ae_of_all _ fun Y => tailWeight_nonneg p (Fin.tail Y))
    (tailWeight_integrable hp hp' (compact_centered hR.le hr'.le k))).trans ?_
  rw [integral_centered hp hp' hR.le hr'.le, mul_assoc, mul_comm (r^3)]
  exact mul_le_mul_of_nonneg_right ((le_abs_self E).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity)

theorem density_ball (hp : 0 < p) (hp' : p < 3) (hL : IsCompact L) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ r : ℝ, t.val ≤ r →
      ∀ (j : Fin 3) (s : Bool) (k : Fin n),
        let v := (Real.sqrt 2 * t.val) • faceDirection j s
        (∫ Y in region L r k, t.val ^ p * density p v Y) ≤ D * r ^ 3 := by
  obtain ⟨D,hD,hd⟩ := twoVertex_cluster_bound hp hp' hL
  obtain ⟨E,hE,he⟩ := tail_weight_ball hp hp' hL
  refine ⟨D + 2*E, by positivity, ?_⟩
  intro t ht r hr j s k v
  have hr' := t.property.trans_le hr
  have hi : IntegrableOn (TwoPointRow.product p v) (region L r k) :=
    ((twoVertex_integrable hp hp' v n).integrableOn_isCompact hL).mono_set (region_sub _ _ _)
  have hi' := ((tailWeight_integrable hp hp' hL).mono_set (region_sub L r k)).const_mul
    (1 + ‖v + v‖ ^ (-p))
  have h1 : (∫ Y in region L r k, TwoPointRow.product p v Y) ≤ D * r ^ (3-p) := by
    simpa only [Finset.prod_singleton] using hd v {k} (fun _ => r) (fun _ _ => hr')
      _ (region_sub L r k) (fun Y hY i hi => (Finset.mem_singleton.mp hi).symm ▸ hY.2)
  unfold density
  rw [integral_const_mul, integral_add hi hi', integral_const_mul, mul_add,
    ← mul_assoc (t.val ^ p), add_mul D]
  apply add_le_add
  · refine (mul_le_mul (Real.rpow_le_rpow t.property.le hr hp.le) h1
      (integral_nonneg fun Y => TwoPointRow.product_nonneg p v Y)
      (Real.rpow_nonneg hr'.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hr', show p + (3-p) = 3 by ring, ← Real.rpow_natCast r 3]
    norm_num
  · rw [mul_assoc (2:ℝ)]
    exact mul_le_mul (scaled_charge hp.le ht j s) (he r hr' k)
      (integral_nonneg fun Y => tailWeight_nonneg p (Fin.tail Y)) zero_le_two

theorem sum_cost (hp : 0 < p) (hp' : p < 3) (hL : IsCompact L) (hd : 0 ≤ d) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u →
      ∀ (j : Fin 3) (s : Bool), let v := (Real.sqrt 2 * t.val) • faceDirection j s
        (∑ k, ∫ Y in region L ((d+2)*u) k, A * (t.val ^ p * density p v Y)) ≤ D * u ^ 3 := by
  obtain ⟨D,hD,hb⟩ := density_ball hp hp' hL
  let E := A * (D * (d+2)^3)
  have he : 0 ≤ E := by unfold E; positivity
  refine ⟨(n : ℝ) * E + 1, by positivity, ?_⟩
  intro t ht u hu j s v
  have hu' := t.property.trans_le hu
  have hr : t.val ≤ (d+2)*u :=
    hu.trans (le_mul_of_one_le_left hu'.le (by linarith))
  have hle (k : Fin n) :
      (∫ Y in region L ((d+2)*u) k, A * (t.val ^ p * density p v Y)) ≤ E * u^3 := by
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hb t ht _ hr j s k) hA).trans_eq ?_
    simp only [E, mul_pow, mul_assoc]
  refine (Finset.sum_le_sum (fun k _ => hle k)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Leg
end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
