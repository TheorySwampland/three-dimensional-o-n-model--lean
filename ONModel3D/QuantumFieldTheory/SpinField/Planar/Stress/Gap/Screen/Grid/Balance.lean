module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Rate

/-! # Summing the current estimates and restoring the whole middle field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A C t δ : ℝ} {M : ℕ}

theorem cross_mono (o : ↥(Pressure.volume R)) (ht : 0 < t) {w w' : Site → ℝ}
    (hw : 0 ≤ w) (hww' : w ≤ w') :
    Positive.cross (Positive.W o) (ends R t + w') (Positive.v R t) (Positive.u R t) ≤
      Positive.cross (Positive.W o) (ends R t + w) (Positive.v R t) (Positive.u R t) := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => ?_) (v_nonneg ht.le R i.val)
  exact mul_le_mul_of_nonneg_left (Dose.K_anti (first o) (last o) (Positive.W_nonneg R)
    (add_nonneg (ends_nonneg ht.le R) hw) (add_le_add le_rfl hww') _ _) (u_nonneg ht.le R j.val)

theorem gradient_bound {s : Finset Site} {Z : Site → Fin 3 → ℝ} {P : Site → ℝ} {D B : ℝ}
    (h : ∀ j a, |Z j a| ≤ D * (C * (P j / B + 1 / (M:ℝ)^12))) :
    -(∑ j ∈ s, ∑ a, Z j a) ≤
      3 * D * C * ((∑ j ∈ s, P j) / B + (s.card:ℝ) / (M:ℝ)^12) := by
  simp only [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
    (fun a _ => (neg_le_abs (Z j a)).trans (h j a)))).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  ring

theorem whole_bound (hν : IsFreeBoundaryState betaChi ν) (h : Scale r (M*r) R)
    (hM : 128 ≤ M) (hl : M^5*r ≤ R) (hu : R ≤ 2*M^5*r)
    (hS : S ∈ states R (M*r)) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hread : Reads ν C M r) (o : ↥(Pressure.volume R)) (ht : 0 < t)
    (hs : (∑ i ∈ region (Pressure.volume R) (zone R (M*r)),
      localResponse o (M*r) t (dose ν (M*r)) S i) ≤ A * Report.unit ν (M*r)) :
    Positive.cross (Positive.W o) (ends R t + full R (dose ν (M*r)))
      (Positive.v R t) (Positive.u R t) ≤ price C A / M := by
  let L := M*r
  let δ := dose ν L
  let w := bias L δ S
  have hδ := dose_pos hν h.block
  have hw : 0 ≤ w := bias_nonneg hδ.le _ _
  refine (cross_mono o ht hw (bias_full h.block h.large hS hδ.le)).trans ?_
  have hv := Positive.ward o ht.le hw (potential R L r S)
    (potential_nonneg h S) (potential_inner h S) (potential_seam h S)
  refine hv.trans ?_
  change -Twist.average (tilted o t w)
    (sample _ (Positive.gradient _ (potential R L r S))) ≤ _
  rw [average_gradient h]
  have hz := gradient_bound (s := nodes R r) (node_estimate hν h hS hC hread o ht)
  refine hz.trans (le_trans ?_ (rate hν hA hC hM h.pos hl hu))
  refine mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right ?_ (Report.unit_pos hν h.pos).le) le_rfl) (by positivity)
  exact (amount_sum h.pos (response_nonneg o ht.le w) (nodes R r) R L).trans
    (mul_le_mul_of_nonneg_left hs overlap_nonneg)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
