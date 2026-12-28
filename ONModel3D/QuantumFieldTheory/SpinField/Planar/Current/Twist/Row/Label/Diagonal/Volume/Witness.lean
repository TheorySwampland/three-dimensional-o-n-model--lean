module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Witness

/-! Forcing on half a set at a time turns the marked exchange
into a lower bound for a full two-label sum. The two sets of
ordinary partners are retained at the same dyadic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Collision.Fusion (A B)
open Scaling.Collision.Fusion.Estimate (far H Apart)
open NonGaussian Scaling.Thermal.Length.Ratio

def apart (d : ℝ) (ν : Scaling.Collision.State) (x u v : Site) :=
  if d ≤ dist u v then H ν x u v else 0

theorem apart_nonneg {β : ℝ} (hb : 0 ≤ β) (d : ℝ) (x u v : Site) :
    0 ≤ apart d (XY.freeState β) x u v := by
  unfold apart
  split
  · exact fourPoint_nonneg hb ..
  · exact le_rfl

private theorem dense {α : Type} (U V Y W : Finset α) (f : α → α → ℝ)
    {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hu : m ≤ U.card) (hv : m ≤ V.card) (hy : m ≤ Y.card)
    (hU : U ⊆ W) (hV : V ⊆ W) (hY : Y ⊆ W)
    (hn : ∀ u v, 0 ≤ f u v)
    (h : ∀ u ∈ U, ∀ v ∈ V, ∀ S ⊆ Y, m/2 ≤ S.card →
      t ≤ f u v ∨ ∃ y ∈ S, t ≤ f u y) :
    m * (m/2 * t) ≤ ∑ u ∈ W, ∑ v ∈ W, f u v := by
  have row (u : α) (hu' : u ∈ U) : m/2 * t ≤ ∑ v ∈ W, f u v := by
    have aux {Z : Finset α} (hz : Z ⊆ W) (hc : m/2 ≤ Z.card)
        (hf : ∀ z ∈ Z, t ≤ f u z) : m/2 * t ≤ ∑ v ∈ W, f u v := by
      have hl := Finset.sum_le_sum hf
      rw [Finset.sum_const, nsmul_eq_mul] at hl
      exact ((mul_le_mul_of_nonneg_right hc ht.le).trans hl).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hz fun v _ _ => hn u v)
    let S := Y.filter fun y => f u y < t
    rcases le_total (m/2) (S.card:ℝ) with hs|hs
    · refine aux hV ((half_lt_self hm).le.trans hv) fun v hv' => ?_
      rcases h u hu' v hv' S (Finset.filter_subset _ _) hs with hh|⟨y,hy',hy''⟩
      · exact hh
      · exact ((Finset.mem_filter.mp hy').2.not_ge hy'').elim
    let T := Y.filter fun y => ¬ f u y < t
    have hc : (S.card:ℝ) + T.card = Y.card := by
      unfold S T
      rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
    exact aux ((show T ⊆ Y from Finset.filter_subset _ _).trans hY)
      (by linarith only [hc,hy,hs]) (fun z hz => le_of_not_gt (Finset.mem_filter.mp hz).2)
  have hl := Finset.sum_le_sum row
  rw [Finset.sum_const, nsmul_eq_mul] at hl
  exact ((mul_le_mul_of_nonneg_right hu (by positivity)).trans hl).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hU fun u _ _ => Finset.sum_nonneg fun v _ => hn u v)

private theorem smaller {r : ℕ} {δ : ℝ} {u v : Site} {Y S : Finset Site}
    (h : Apart r δ u v Y) (hs : S ⊆ Y) : Apart r δ u v S :=
  ⟨h.left,h.right,hs.trans h.near,h.gap,fun y hy => h.gapLeft y (hs hy),
    fun y hy => h.gapRight y (hs hy)⟩

theorem witnesses {C c D : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hd : Density D c) :
    ∃ δ > (0:ℝ), ∃ a > (0:ℝ), ∃ N : ℕ, ∀ (β : Band) (j : ℕ), N ≤ j → (2:ℝ)^j * m β ≤ D →
      let ν := XY.freeState (β:ℝ)
      let r := (2:ℕ)^j
      Charge.Regular (B ν) (-Mark.slope) C r →
      a * (r:ℝ)^6 * (A ν r * B ν r) ≤
        ∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), apart (δ * r) ν (far r) u v := by
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨δ,b,K,hδ,hb,hK,d,hp⟩ := Mark.patch_all hC hc hd
  obtain ⟨t,P,hP,ht⟩ := Mark.charges hC' hδ
  obtain ⟨e,he,hl⟩ := Mark.first_floor hC'
  obtain ⟨a,ha,hf⟩ := Mark.force (half_pos hδ) hb hK hP he
  refine ⟨δ,hδ,δ^2 * a / 2, by positivity, max t d, ?_⟩
  intro β j hj hw ν r hr
  have hn := Return.Active.band β
  have hr' : 0 < r := by unfold r; positivity
  obtain ⟨U,V,Y,hU,hV,hY,hs⟩ := hp β j ((le_max_right ..).trans hj) hw hr
  have hm : 0 < δ * (r:ℝ)^3 := by positivity
  obtain ⟨u₀,hu₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le hU))
  obtain ⟨v₀,hv₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (hm.trans_le hV))
  have hsub := Critical.Cut.box_subset (show r ≤ 5*r/2 by omega)
  let x := far r
  have hA := hn.A_pos hr'
  have hB := hn.amplitude_pos r
  refine le_trans (le_of_eq ?_) (dense U V Y (box (5*r/2)) (apart (δ * r) ν x) hm
    (mul_pos ha (mul_pos hA hB)) hU hV hY
    (fun u hu => (hs u hu v₀ hv₀).1.left)
    (fun v hv => (hs u₀ hu₀ v hv).1.right)
    ((hs u₀ hu₀ v₀ hv₀).1.near.trans hsub)
    (apart_nonneg (in_band β.property).1.le (δ * r) x) ?_)
  · ring
  intro u hu v hv S hS hvol
  obtain ⟨hy,hbg⟩ := hs u hu v hv
  have hq := ht β j ((le_max_left ..).trans hj) hr x u v S (smaller hy hS)
    (Mark.outside hy.left).1 (Mark.outside hy.right).1
  have hz : δ/2 * (r:ℝ)^3 ≤ S.card := by linarith only [hvol]
  have hx (y : Site) (hy' : y ∈ S) : (r:ℝ) ≤ dist x y :=
    (Mark.outside (hsub (hy.near (hS hy')))).1
  rcases hf β r x u v S _ _ hr' hA hB (hS.trans hy.near) hz (hl β j hr)
      hx hq (fun y hy' => hbg y (hS hy')) with h|⟨y,hy',h⟩
  · exact Or.inl (by rw [apart, ite_eq_left hy.gap]; exact h)
  · rw [H, fourPoint_comm_right] at h
    exact Or.inr ⟨y,hy',by rw [apart, ite_eq_left (hy.gapLeft y (hS hy'))]; exact h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
