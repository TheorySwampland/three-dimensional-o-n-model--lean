module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Connect
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit

/-! Convert a bound for two separate labels at first entrance into
a bound using a single holding time in the original graph. At bounded
radii the first entrance at a specified point suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Time

open NonGaussian NonGaussian.Bridge
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical

open Label (diagonal pairs)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (G : Bridge.Graph I E) {q : I → ℝ} {a b : I}

theorem point (hq : 0 ≤ q) (x : I) (hx : q x = 1) :
    visit G q a b (fun i => i = x) ≤ ENNReal.ofReal (four G a b x x q) := by
  rw [visit_self G hq,← four_rejoin G (A := fun i => i = x) hq rfl rfl]
  refine enter_mono G hq ?_
  rintro _ rfl r hr _ he
  rw [four,Sector.residual_pair G hr,pairResponse,pairSource_at_start,he _ rfl,hx,
    one_mul,response_eq]

theorem diag_nonneg (q : I → ℝ) (D : Finset α) (P : α → I) (x y : I) :
    0 ≤ diagonal G q D P x y :=
  Finset.sum_nonneg fun _ _ => four_nonneg ..

theorem finite (hq : 0 ≤ q) {A : I → Prop} {D : Finset α} {P : α → I}
    (hfull : ∀ v ∈ D, q (P v) = 1) (hc : ∀ i, A i → ∃ v ∈ D, P v = i) :
    (visit G q a b A).toReal ≤ diagonal G q D P a b := by
  refine ENNReal.toReal_le_of_le_ofReal (diag_nonneg ..) ?_
  unfold diagonal
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => four_nonneg ..)]
  refine le_trans ?_ (Finset.sum_le_sum (s := D) fun v hv =>
    point G (a := a) (b := b) hq (P v) (hfull v hv))
  unfold visit tested
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun w => ?_
  by_cases h : ∃ x ∈ w, A x
  · obtain ⟨x,hx,ha⟩ := h
    obtain ⟨v,hv,rfl⟩ := hc x ha
    refine le_trans ?_ (Finset.single_le_sum (f := fun u =>
      mark (fun i => i = P u) w * ordinary G q a b w) (fun _ _ => zero_le) hv)
    simp only [mark,ite_eq_left (show ∃ i ∈ w, A i from ⟨_,hx,ha⟩),
      ite_eq_left (show ∃ i ∈ w, i = P v from ⟨_,hx,rfl⟩),le_refl]
  rw [mark,ite_eq_right h,zero_mul]
  exact zero_le

variable {G} {D W : Finset α} {P : α → I} {K s b₂ U V : ℝ}
  {A B : I → Prop}

theorem local_test (h : Label.Diagonal.Local G q D P W K s b₂)
    (hK : K ≤ U) (hU : 16 * K^2 ≤ U)
    (hr : (visit G q a b B).toReal * s ≤ U * product G q a b D P) :
    Arrival.Local G q a b B D P s U := by
  have hn := h.card_pos
  have hk := h.pos
  have hs := h.positive
  refine ⟨hr,?_,?_⟩
  · have hc := Arrival.product_connect G hs
      (show 0 < K * (D.card:ℝ) * s by positivity) D P (h.injective.mono h.inside)
      (fun _ hi => h.full _ (h.inside hi))
      (fun _ hi _ hj => h.lower _ (h.inside hi) _ (h.inside hj))
      (fun _ hi => h.col (h.inside hi) h.inside) a b
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hU (response_nonneg ..)) hs.le)
    apply le_of_mul_le_mul_left _ hs
    exact hc.trans_eq (by rw [show K*(D.card:ℝ)*s/D.card = K*s by field_simp]; ring)
  · have hw : (∑ i ∈ D, ∑ j ∈ D, response G q (P i) (P j)) ≤
        (D.card:ℝ) * (K * (D.card:ℝ) * s) := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => h.sum (h.inside hi) h.inside
    rw [window,inv_mul_le_iff₀ (by positivity)]
    linarith only [hw,mul_le_mul_of_nonneg_left hK
      (show 0 ≤ (D.card:ℝ)^2 * s by positivity)]

theorem local_rejoin (h : Label.Diagonal.Local G q D P W K s b₂)
    (hq : 0 ≤ q) (hV : 0 < V) (hn : V ≤ D.card)
    (ha : ¬ A a) (hi : ∀ i, B i → A i) (hf : ∀ x ∈ D, A (P x))
    (hK : K ≤ U) (hU : 16*K^2 ≤ U)
    (hl : ∀ j r, Entered G q A j r → Label.Diagonal.Local G r D P W K s b₂)
    (hp : ∀ j r, Entered G q A j r →
      (visit G r j b B).toReal * s ≤ U * product G r j b D P) :
    (visit G q a b B).toReal ^ 2 * (V*b₂) ≤
      (2*U^3*Label.Diagonal.cost K) * (visit G q a b A).toReal * diagonal G q D P a b := by
  have hs := h.positive
  have hb := h.double
  have hd := h.card_pos
  have hu := h.pos.trans_le hK
  have ht := Arrival.relay G hq ha hi hf hs hu.le
    (fun j r he => local_test (hl j r he) hK hU (hp j r he))
  have he : average G D P a b q * (V*b₂) ≤ s * (Label.Diagonal.cost K * diagonal G q D P a b) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn hb.le) (average_nonneg G D P a b q)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.normalized a b) hs.le)
    unfold average pairs
    exact le_of_eq (by field_simp)
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = ((visit G q a b B).toReal ^ 2 * s) * (V*b₂) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ht (mul_pos hV hb).le).trans
      (by rw [mul_assoc (2*U^3 * _)]
          exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Time
end
