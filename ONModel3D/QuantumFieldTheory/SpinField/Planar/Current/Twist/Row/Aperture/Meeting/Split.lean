module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Puncture
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Point

/-! Splitting at an arbitrary charge tilt below three. The marked
exchange can avoid a set of small volume, because the very same
set is removed from the two endpoint boxes and the witness box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting

open Filter StatisticalMechanics PhaseDiagram NonGaussian Bridge NearLeg
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Split hiding puncture many neighbor point atRecord
open Scaling.Collision.Fusion (A B)
open Scaling.Collision.Fusion.Estimate (H far Apart)
open NonGaussian.Threshold (axial)
open Scaling.Thermal.Length.Return (Active)

variable {C c D K T ρ a : ℝ}

private theorem puncture (hρ : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) (hc : 0 < c) (hd : Density D c) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∃ N : ℕ, ∀ (β : Band) (j : ℕ),
      N ≤ j → (2:ℝ)^j * m β ≤ D →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-ρ) C (2^j) →
      ∀ F : Finset Site, (F.card:ℝ) < δ * (↑(2^j:ℕ):ℝ)^3 →
      ∃ u v : Site, Outside (2^j) F u ∧ Outside (2^j) F v ∧
        a * (A ν (2^j) * B ν (2^j)) ≤ H ν 0 u v := by
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨p⟩ := Label.Compare.level hρ hh
  obtain ⟨δ,b,K,hδ,hb,hK,d,hp⟩ := Label.Compare.patch_all hρ hh hC
  obtain ⟨t,P,hP,ht⟩ := Label.Compare.charges p hρ hh hC hδ
  obtain ⟨e,he,hl⟩ := Label.Compare.first_floor p hC'
  obtain ⟨a,ha,hf⟩ := Label.Compare.force p (half_pos hδ) hb hK hP he
  refine ⟨δ/2,a*c,half_pos hδ,mul_pos ha hc,max t d,?_⟩
  intro β j hj hw ν hr F hF
  have hν := Active.band β
  have hR : 0 < (2:ℕ)^j := by positivity
  obtain ⟨U,V,Y,hU,hV,hvol,he⟩ := hp β j ((le_max_right ..).trans hj) hr
  let x := far (2^j)
  let T := F.image (fun z => z + x)
  have hT : (T.card:ℝ) < δ/2 * (↑(2^j:ℕ):ℝ)^3 :=
    lt_of_le_of_lt (Nat.cast_le.mpr Finset.card_image_le) hF
  have h₀ : (T.card:ℝ) < δ * (↑(2^j:ℕ):ℝ)^3 :=
    hT.trans_le (mul_le_mul_of_nonneg_right (half_le_self hδ.le) (by positivity))
  obtain ⟨u,hu⟩ := Finset.sdiff_nonempty_of_card_lt_card (Nat.cast_lt.mp (h₀.trans_le hU))
  obtain ⟨v,hv⟩ := Finset.sdiff_nonempty_of_card_lt_card (Nat.cast_lt.mp (h₀.trans_le hV))
  obtain ⟨hu,hu'⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hy,hbg⟩ := he u hu v hv
  have ha' : Apart (2^j) δ u v (Y \ T) :=
    ⟨hy.left,hy.right,Finset.sdiff_subset.trans hy.near,hy.gap,
      fun z hz => hy.gapLeft z (Finset.sdiff_subset hz),
      fun z hz => hy.gapRight z (Finset.sdiff_subset hz)⟩
  have hy' : δ/2 * (↑(2^j:ℕ):ℝ)^3 ≤ ((Y \ T).card : ℝ) := by
    have h : (Y.card:ℝ) ≤ ((Y \ T).card:ℝ) + T.card := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    linarith only [h,hT,hvol]
  have near (y : Site) (h : y ∈ Y \ T) : y ∈ box (5*2^j/2) :=
    Critical.Cut.box_subset (show 2^j ≤ 5*2^j/2 by omega) (ha'.near h)
  have hx (y : Site) (h : y ∈ Y \ T) : (↑(2^j:ℕ):ℝ) ≤ dist x y := (Ratio.Mark.outside (near y h)).1
  have hg := ht β j ((le_max_left ..).trans hj) hr x u v _ ha'
    (Ratio.Mark.outside hy.left).1 (Ratio.Mark.outside hy.right).1
  have hs := hf β _ x u v _ _ _ hR (hν.axial_pos (2^j)) (hν.amplitude_pos _) ha'.near
    hy' (hl β j hr) hx hg (fun z hz => hbg z (Finset.sdiff_subset hz))
  have hb' : c * A ν (2^j) ≤ axial ν (2^j) :=
    hd β β.property (2^j) hR (by simpa only [Nat.cast_pow,Nat.cast_two] using hw)
  have hscale : a*c * (A ν (2^j) * B ν (2^j)) ≤ a * (axial ν (2^j) * B ν (2^j)) := by
    rw [mul_assoc,← mul_assoc c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (hν.amplitude_pos _).le) ha.le
  rcases hs with h|⟨y,hy'',h⟩
  · refine ⟨u-x,v-x,translate hy.left hu',translate hy.right hv',?_⟩
    rw [H,Return.Label.center hν] at h
    exact hscale.trans h
  · refine ⟨y-x,u-x,translate (near _ hy'') (Finset.mem_sdiff.mp hy'').2,translate hy.left hu',?_⟩
    rw [H,Return.Label.center hν] at h
    exact hscale.trans h

private theorem many (hρ : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) (hc : 0 < c) (hd : Density D c) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∃ N : ℕ, ∀ (β : Band) (i : ℕ),
      N ≤ i → (2:ℝ)^i * m β ≤ D →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-ρ) C (2^i) →
      ∀ x : Site, ∃ E ⊆ box (8*2^i), δ * (↑(2^i:ℕ):ℝ)^3 ≤ (E.card:ℝ) ∧
        ∀ w ∈ E, (↑(2^i:ℕ):ℝ) ≤ ‖w‖ ∧ a * B ν (2^i) * twoPoint ν x ≤ fourPoint ν 0 0 w x := by
  obtain ⟨δ,b,hδ,hb,N,h⟩ := puncture hρ hh hC hc hd
  have hf := factor_pos
  let a := b/(2*factor)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨δ,a,hδ,ha,N,?_⟩
  intro β i hi hm ν hr x
  have hν : Active ν := Active.band β
  have hG := hν.twoPoint_pos x
  have hB := hν.amplitude_pos (2^i)
  let L := a * B ν (2^i) * twoPoint ν x
  have hL : 0 < L := mul_pos (mul_pos ha hB) hG
  let E := (box (8*2^i)).filter (fun w => (↑(2^i:ℕ):ℝ) ≤ ‖w‖ ∧ L ≤ fourPoint ν 0 0 w x)
  refine ⟨E,Finset.filter_subset ..,?_,fun w hw => (Finset.mem_filter.mp hw).2⟩
  by_contra! he
  obtain ⟨u,v,hu,hv,hl⟩ := h β i hi hm hr E he
  have ht (p q : Site) (hp : Outside (2^i) E p) (hq : Outside (2^i) E q) :
      fourPoint ν 0 0 p x * twoPoint ν q < L * (factor * A ν (2^i)) := by
    have hn : fourPoint ν 0 0 p x < L :=
      lt_of_not_ge fun hn => hp.2.2 (Finset.mem_filter.mpr ⟨hp.1,hp.2.1,hn⟩)
    have hh : twoPoint ν q ≤ factor * A ν (2^i) := by
      simpa only [sub_zero] using Ratio.Mark.short_leg hν (by positivity : 0 < (2:ℕ)^i)
        (x := q) (u := 0) (by rw [dist_zero_right]; exact hq.2.1)
    exact (mul_lt_mul_of_pos_right hn (hν.twoPoint_pos q)).trans_le
      (mul_le_mul_of_nonneg_left hh hL.le)
  have hs := ((mul_le_mul_of_nonneg_right hl hG.le).trans
    (Return.Label.origin_triangle hν u v x)).trans_lt (add_lt_add (ht u v hu hv) (ht v u hv hu))
  have heq : b * (A ν (2^i) * B ν (2^i)) * twoPoint ν x = 2 * (L * (factor * A ν (2^i))) := by
    unfold L a
    field_simp
  rw [← two_mul, ← heq] at hs
  exact hs.false

private theorem neighbor (hρ : 0 ≤ ρ) (hh : ρ < 3) (hC : 1 ≤ C) (hc : 0 < c) (hd : Density D c) (hK : 0 < K) (hT : 0 < T) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (β : Band) (i : ℕ), (2:ℝ)^i * m β ≤ D →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-ρ) C (2^i) →
      ∀ (x y u : Site) (G W : ℝ), 0 < G → 0 < W →
      (∀ w ∈ move u (box (8*2^i)), Remote ν x K G w) →
      fourPoint ν x y u u ≤ T * G * W →
      ∃ E ⊆ move u (box (8*2^i)), δ * (↑(2^i:ℕ):ℝ)^3 ≤ (E.card:ℝ) ∧
        ∀ w ∈ E, fourPoint ν x y u w * relative β i ≤ L * G * W := by
  obtain ⟨δ,a,hδ,ha,N,hmany⟩ := many hρ hh hC hc hd
  let M := columnCost K * T / (a*c)
  have hM : 0 < M := by
    have hp := columnCost_pos K
    unfold M
    positivity
  refine ⟨min (δ/2) (((2:ℝ)^N)^3)⁻¹,max (2*M/δ) (2*T),by positivity,by positivity,?_⟩
  intro β i hm ν hr x y u G W hG hW hrem hdiag
  have hu : u ∈ move u (box (8*2^i)) := by simp [mem]
  have hβ := in_band β.property
  have hq := relative_pos hβ.1 i
  rcases le_or_gt N i with hi|hi
  · obtain ⟨E,hE,hvol,he⟩ := hmany β i hi hm hr (x-u)
    have hs : move u E ⊆ move u (box (8*2^i)) := Finset.map_subset_map.mpr hE
    have h (w) (hw : w ∈ move u E) :
        (↑(2^i:ℕ):ℝ) ≤ ‖w-u‖ ∧ a * B ν (2^i) * twoPoint ν (x-u) ≤ fourPoint ν u u w x := by
      have hw' : w-u ∈ E := by rw [← mem_move u,add_sub_cancel]; exact hw
      rw [Return.Label.center (Active.band β) u w x]
      exact he (w-u) hw'
    have hsum := average hc hd ha hK hT hG hW β i hm (hrem _ hu) hdiag hs
      (fun w hw => hrem w (hs hw)) h
    have hv : δ * (↑(2^i:ℕ):ℝ)^3 ≤ ((move u E).card:ℝ) := by
      rw [move,Finset.card_map]; exact hvol
    have hn (w : Site) : 0 ≤ fourPoint ν x y u w * relative β i :=
      mul_nonneg (fourPoint_nonneg hβ.1.le _ _ _ _) hq.le
    obtain ⟨F,hF,hV,hf⟩ := small hδ hM hG hW hn hv hsum
    refine ⟨F,hF.trans hs,(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans hV,
      fun w hw => ?_⟩
    exact (hf w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hG.le) hW.le)
  · refine ⟨{u},Finset.singleton_subset_iff.mpr hu,?_,?_⟩
    · rw [Finset.card_singleton,Nat.cast_one,Nat.cast_pow,Nat.cast_two]
      refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hi.le) _
    · intro w hw
      obtain rfl := Finset.mem_singleton.mp hw
      refine (mul_le_mul hdiag (relative_le β.property i) hq.le (by positivity)).trans ?_
      rw [show T * G * W * 2 = 2*T*G*W by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hG.le) hW.le

private theorem point (hρ : 0 ≤ ρ) (hh : ρ < 3) (hc : 0 < c) (hd : Density D c) (hC : 1 ≤ C)
    (ha : 0 < a) (A : ℝ) (B : ℕ) :
    ∃ (J : ℕ) (U : ℝ), 0 < U ∧ ∀ (β : Band) (i j : ℕ), i + J ≤ j →
      (2:ℝ)^j * m β ≤ D → let ν := XY.freeState (β:ℝ)
      Charge.Regular (Qualification.amplitude ν) (-ρ) C (2^i) →
      ∀ z, ∀ e ∈ ends a A j z, ∀ u ∈ move z (box (3*(B*2^i))), ∀ v ∈ move z (box (3*(B*2^i))),
        fourPoint ν e.1 e.2 u v * relative β i ≤ U * g β j * width ν ρ j := by
  obtain ⟨J,K,T,hK,hT,hout⟩ := outer hc hd (3*B+8) A ρ ha
  obtain ⟨δ,L,hδ,hL,hn⟩ := neighbor hρ hh hC hc hd hK hT
  obtain ⟨N,hN⟩ := volume (3*B+8) hδ
  refine ⟨J,cost K T L N,cost_pos hK hT hL N,?_⟩
  intro β i j hij hm ν hr z e he u hu v hv
  have hν : Active ν := Active.band β
  have hi := dyadic_mono (in_band β.property) (show i ≤ j by omega) hm
  have hg : 0 < g β j := hν.axial_pos _
  have hw := hν.width_pos ρ j
  have ho := hout β i j hij hm z e he
  let S := move z (box ((3*B+8)*2^i))
  have hs (w) (h : w ∈ move z (box (3*(B*2^i)))) : move w (box (8*2^i)) ⊆ S := by
    intro t ht
    unfold S
    rw [Nat.add_mul,Nat.mul_assoc 3]
    exact enlarged h ht
  have hsub : move z (box (3*(B*2^i))) ⊆ S := fun w h => hs w h (by simp [mem])
  have hdiag (w) (h : w ∈ move z (box (3*(B*2^i)))) := (ho w (hsub h)).2
  refine spread β.property hK hT hL hg hw (hN z i) hsub (fun w h => (ho w h).1)
    hdiag ?_ hu hv
  intro w h
  obtain ⟨E,hE,hvol,he'⟩ := hn β i hi hr e.1 e.2 w _ _ hg hw
    (fun t ht => (ho t (hs w h ht)).1) (hdiag w h)
  exact ⟨E,hE.trans (hs w h),hvol,he'⟩

/-- The charge history is imposed only on the inner endpoint. -/
theorem split (hρ : 0 ≤ ρ) (hh : ρ < 3) (hc : 0 < c) (hd : Density D c) : AtRecord D ρ := by
  intro C hC a A ha
  refine Frequently.of_forall fun B => ?_
  obtain ⟨J,U,hU,h⟩ := point hρ hh hc hd hC ha A B
  refine ⟨J,U,hU,fun β hb i j hij hm hr z e he => ?_⟩
  exact pair_average (h ⟨β,hb⟩ i j hij hm hr z e he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting
