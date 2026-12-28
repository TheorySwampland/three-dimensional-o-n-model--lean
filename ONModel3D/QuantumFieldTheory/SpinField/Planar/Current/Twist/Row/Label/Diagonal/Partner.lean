module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Count

/-! A mark with two separated legs supplies many partners for an
arbitrary exterior vertex. Trim the exterior response once and a
different ordinary row for each choice of the target and the anchor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four four_nonneg)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]

theorem triangle (G : Graph I E) (q : I → ℝ) (y : I) {u v i : I}
    (hu : q u = 1) (hv : q v = 1) (hi : q i = 1) :
    four G u v i i q * response G q y i ≤
      four G y u i i q * response G q v i + four G y v i i q * response G q u i := by
  have h := mul_le_mul_of_nonneg_left
    (fourier_pair_triangle G (G.weaken_nonneg q) u v y i) (Real.sqrt_nonneg (q y))
  simp only [sq, mul_comm (evaluation u) (evaluation y),
    mul_comm (evaluation v) (evaluation y)] at h
  simp only [Jump.four_formula, response, hu, hv, hi, Real.sqrt_one, mul_one, one_mul]
  linarith only [h]

structure Anchor (G : Graph I E) (q : I → ℝ) (D : Finset α) (P : α → I)
    (K g b : ℝ) (i : α) (V : Finset α) (y : I) (j v : α) (S : Finset α) : Prop where
  mem : v ∈ V
  good : b * response G q y (P i) ≤ loss K * four G y (P v) (P i) (P i) q
  target : response G q (P j) (P v) ≤ cap K * g
  inside : S ⊆ V
  size : (D.card:ℝ) ≤ loss K * S.card
  spread : ∀ u ∈ S, b * response G q y (P i) ≤ loss K * four G y (P u) (P i) (P i) q
  weak : ∀ u ∈ S, response G q y (P u) ≤ cap K * response G q y (P i)
  pair : ∀ u ∈ S, response G q (P u) (P v) ≤ cap K * g

variable {G : Graph I E} {q : I → ℝ} {D B V : Finset α} {P : α → I} {K g b : ℝ}
    {i j : α} {y : I} (h : Local G q D P B K g b)

namespace Local
include h

theorem large (hi : i ∈ D) (s : Spread G q D P B K g b i V)
    (hy : 0 < response G q y (P i)) :
    3 * (D.card:ℝ) ≤ loss K *
      (V.filter fun u => b * response G q y (P i) ≤ loss K * four G y (P u) (P i) (P i) q).card := by
  refine many V (fun u v => four G (P u) (P v) (P i) (P i) q)
    (fun u => four G y (P u) (P i) (P i) q) h.one h.card_pos h.positive h.double hy
    (h.small s.inside) s.upper s.mass ?_
  intro u hu v hv
  refine (triangle G q y (h.full u (s.inside hu)) (h.full v (s.inside hv))
    (h.full i (h.inside hi))).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (s.leg v hv) (four_nonneg ..))
    (mul_le_mul_of_nonneg_left (s.leg u hu) (four_nonneg ..))

theorem trim_row {S : Finset α} (hs : S ⊆ B) (hj : j ∈ B) :
    loss K * S.card ≤ loss K *
      (S.filter fun u => response G q (P u) (P j) ≤ cap K * g).card + D.card := by
  refine trim S _ h.one h.positive (fun _ _ => response_nonneg ..) ((h.col hj hs).trans ?_)
  have hk := h.pos
  have hg := h.positive
  linarith only [show 0 ≤ K * (D.card:ℝ) * g by positivity]

theorem anchor (hi : i ∈ D) (s : Spread G q D P B K g b i V)
    (hy : 0 < response G q y (P i)) (hj : j ∈ V) :
    ∃ v S, Anchor G q D P K g b i V y j v S := by
  let U := V.filter fun u => b * response G q y (P i) ≤ loss K * four G y (P u) (P i) (P i) q
  let T := U.filter fun u => response G q y (P u) ≤ cap K * response G q y (P i)
  have hu : U ⊆ V := Finset.filter_subset _ _
  have ht : T ⊆ U := Finset.filter_subset _ _
  have hr : 3 * (D.card:ℝ) ≤ loss K * U.card := h.large hi s hy
  have hT : 2 * (D.card:ℝ) ≤ loss K * T.card := by
    have hw : loss K * U.card ≤ loss K * T.card + D.card :=
      trim U (fun u => response G q y (P u)) h.one hy (fun _ _ => response_nonneg ..)
        (h.external (h.inside hi) (hu.trans s.inside) y)
    linarith only [hr, hw]
  let F (v : α) := T.filter fun u => response G q (P u) (P v) ≤ cap K * g
  have hF (v) (hv : v ∈ V) : (D.card:ℝ) ≤ loss K * (F v).card := by
    have hw : loss K * T.card ≤ loss K * (F v).card + D.card :=
      h.trim_row (ht.trans (hu.trans s.inside)) (s.inside hv)
    linarith only [hT, hw]
  have hJ := pos_of_mul_pos_right (h.card_pos.trans_le (hF j hj)) (loss_pos h.one).le
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hJ)
  obtain ⟨hvt,hvj⟩ := Finset.mem_filter.mp hv
  obtain ⟨hvv,hvg⟩ := Finset.mem_filter.mp (ht hvt)
  have hsub : F v ⊆ T := Finset.filter_subset _ _
  refine ⟨v, F v, hvv, hvg, (response_comm ..).trans_le hvj,
    hsub.trans (ht.trans hu), hF v hvv, ?_, ?_, ?_⟩
  · exact fun u h' => (Finset.mem_filter.mp (ht (hsub h'))).2
  · exact fun u h' => (Finset.mem_filter.mp (hsub h')).2
  · exact fun u h' => (Finset.mem_filter.mp h').2

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
