module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Eventual

/-! An upper bound for each short leg and each marked pair on the
graph. The strict inequalities for the limiting windows allow the
finite graph comparison factor to tend to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Relative.Probe (frame frame_span)
open Threshold
open Harmonic (Limit.Joint)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ}
  {v : ℕ → ℕ} {M n : ℕ} {S : Arrival}

private theorem Ready.inj (hS : S.Ready M n) (hM : 16 ≤ M) :
    Set.InjOn S.loc (↑(S.panel n)) := by
  intro x hx y hy he
  exact (hS.left _ (panel_subset hM (mem_panel.mp hx))).symm.trans
    ((congrArg S.P he).trans (hS.left _ (panel_subset hM (mem_panel.mp hy))))

theorem Ready.card (hS : S.Ready M n) (hM : 16 ≤ M) :
    ((2:ℝ)^n)^3 ≤ (S.panel n).card := by
  have hi : Set.InjOn S.P (↑(frame S.o n)) := by
    intro x hx y hy he
    exact (hS.right _ (panel_subset hM hx)).symm.trans
      ((congrArg S.loc he).trans (hS.right _ (panel_subset hM hy)))
  rw [hS.panel_eq hM,Finset.card_image_of_injOn hi,frame,Relative.block_card]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) 3

theorem Bounds.near (h : S.Bounds ν n) (hν : IsFreeBoundaryState betaChi ν)
    (hS : S.Ready M n) (hM : 16 ≤ M) (w : S.I) (hw : w ∈ S.panel n)
    {T : Finset S.I} (hT : T ⊆ S.panel n) (r : ℕ) :
    (∑ z ∈ T.filter (fun z => S.loc z - S.loc w ∈ box r), response S.graph S.q w z)
      ≤ 2 * boxSum ν r := by
  let D := T.filter (fun z => S.loc z - S.loc w ∈ box r)
  have hi : Set.InjOn (fun z => S.loc z - S.loc w) (↑D) := by
    intro x hx y hy he
    exact hS.inj hM (hT (Finset.mem_filter.mp hx).1)
      (hT (Finset.mem_filter.mp hy).1) (sub_left_inj.mp he)
  have hs : D.image (fun z => S.loc z - S.loc w) ⊆ box r := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hz).2
  have hl : ∑ z ∈ D, twoPoint ν (S.loc z - S.loc w) ≤ boxSum ν r := by
    rw [← Finset.sum_image hi]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs fun z _ _ => twoPoint_nonneg hν z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [response_comm]
  exact h.twice hν z (hT (Finset.mem_filter.mp hz).1) w hw

theorem sparse (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hM : 16 ≤ M)
    (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ S : Arrival,
      S.Ready M (v i) → S.Bounds ν (v i) →
      ∀ T ⊆ S.panel (v i), (T.card:ℝ) ≤ ρ * ((2:ℝ)^(v i))^3 →
        ∑ z ∈ T, response S.graph S.q S.a z ≤ ε * S.row (v i) := by
  obtain ⟨c,hc,hl⟩ := Harmonic.Pair.fixed_lower h .magnetic 32
  obtain ⟨n,hn⟩ := Full.inner h hη (show 0 < ε*c/32 by positivity)
  obtain ⟨C,hC,hu⟩ := Full.outer h hη n
  refine ⟨ε*c/(32*C),by positivity,?_⟩
  filter_upwards [hl,hn,hu] with i hl hn hu S hS hp T hT hc'
  have hA : 0 < axial ν (2^(v i)) := Harmonic.Pair.positive h.free .magnetic _
  have hV : 0 < ((2:ℝ)^(v i))^3 := by positivity
  have hlow (x z : S.I) (hx : x ∈ S.panel (v i)) (hz : z ∈ S.panel (v i)) :
      c/2 * axial ν (2^(v i)) ≤ response S.graph S.q x z := by
    refine le_trans ?_ (hp.lower _ hx _ hz)
    have hh := hl _ (frame_span (mem_panel.mp hz) (mem_panel.mp hx))
    change c * axial ν (2^(v i)) ≤ twoPoint ν (S.loc x - S.loc z) at hh
    linarith only [hh]
  let D := ε*c/8 * (((2:ℝ)^(v i))^3 * axial ν (2^(v i)))
  have hup (w : S.I) (hw : w ∈ T) : ∑ z ∈ T, response S.graph S.q w z ≤ D := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not T fun z => S.loc z-S.loc w ∈ box (2^(v i-n))]
    have h₁ := (hp.near h.free hS hM w (hT hw) hT _).trans (mul_le_mul_of_nonneg_left hn zero_le_two)
    have h₂ : ∑ z ∈ T.filter (fun z => S.loc z-S.loc w ∉ box (2^(v i-n))),
        response S.graph S.q w z ≤ T.card * (2 * (C * axial ν (2^(v i)))) := by
      refine (Finset.sum_le_card_nsmul _ _ (2 * (C * axial ν (2^(v i)))) fun z hz => ?_).trans ?_
      · rw [response_comm]
        exact (hp.twice h.free z (hT (Finset.mem_filter.mp hz).1) w (hT hw)).trans
          (mul_le_mul_of_nonneg_left (hu _ (Finset.mem_filter.mp hz).2) zero_le_two)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le ..)) (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hc' (show 0 ≤ 2 * (C * axial ν (2^(v i))) by positivity)
    have h₄ : ε*c/(32*C) * ((2:ℝ)^(v i))^3 * (2 * (C * axial ν (2^(v i)))) =
        ε*c/16 * (((2:ℝ)^(v i))^3 * axial ν (2^(v i))) := by field_simp; norm_num
    unfold D
    linarith only [h₁,h₂,h₃,h₄]
  have hD : 0 < D := by positivity
  have hm (x : S.I) (hx : x ∈ S.panel (v i)) :
      c/2 * axial ν (2^(v i)) * (∑ z ∈ T, response S.graph S.q S.a z) ≤
        4 * D * response S.graph S.q S.a x :=
    Marked.mean (fun z hz => hS.clean hM _ (hT hz)) (hS.clean hM _ hx) (by positivity) hD.le
      (fun z hz => hlow x z hx (hT hz)) hup S.a
  have hk := hS.card hM

  have hs := Finset.card_nsmul_le_sum _ _ _ hm
  rw [nsmul_eq_mul,← Finset.mul_sum] at hs
  have hr : 0 ≤ ∑ z ∈ T, response S.graph S.q S.a z := Finset.sum_nonneg fun _ _ => response_nonneg ..
  have hs' := (mul_le_mul_of_nonneg_right hk (mul_nonneg (show 0 ≤ c/2 * axial ν (2^(v i)) by positivity) hr)).trans hs
  have hz : 0 < ((2:ℝ)^(v i))^3 * (c/2 * axial ν (2^(v i))) := by positivity
  refine le_of_mul_le_mul_left ?_ hz
  calc
    _ = ((2:ℝ)^(v i))^3 * (c/2 * axial ν (2^(v i)) * ∑ z ∈ T, response S.graph S.q S.a z) := mul_assoc ..
    _ ≤ 4 * D * S.row (v i) := hs'
    _ = _ := by
      change 4 * (ε*c/8 * _) * _ = _
      ring

theorem thin (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hM : 16 ≤ M)
    (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ S : Arrival, S.Ready M (v i) → S.Bounds ν (v i) →
      ∀ W : S.I → ℝ, (∀ x, 0 ≤ W x) → (∀ x, W x ≤ 1) → (∀ x, W x ≠ 0 → x ∈ S.panel (v i)) →
        ∑ x, W x ≤ ρ * ((2:ℝ)^(v i))^3 →
          ∑ x, W x * response S.graph S.q S.a x ≤ ε * S.row (v i) := by
  obtain ⟨ρ,hρ,hs⟩ := sparse h hη hM (half_pos hε)
  refine ⟨ε/2*ρ,by positivity,hs.mono fun i hi S hS hp W h₀ h₁ hW hw => ?_⟩
  classical
  let T := (S.panel (v i)).filter fun x => ε/2 ≤ W x
  have hc : (T.card:ℝ) ≤ ρ * ((2:ℝ)^(v i))^3 := by
    have ht : (T.card:ℝ) * (ε/2) ≤ ∑ x, W x := by
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum T W (ε/2) fun x hx => (Finset.mem_filter.mp hx).2).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => h₀ x
    refine le_of_mul_le_mul_right ((ht.trans hw).trans_eq ?_) (half_pos hε)
    ring
  have ht := hi S hS hp T (Finset.filter_subset _ _) hc
  have hn (x : S.I) : 0 ≤ response S.graph S.q S.a x := response_nonneg ..
  have he : ∑ x, W x * response S.graph S.q S.a x =
      ∑ x ∈ S.panel (v i), W x * response S.graph S.q S.a x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    rw [show W x = 0 from by by_contra hh; exact hx (hW x hh),zero_mul]
  rw [he,← Finset.sum_filter_add_sum_filter_not (S.panel (v i)) fun x => ε/2 ≤ W x]
  have h₂ : ∑ x ∈ T, W x * response S.graph S.q S.a x ≤ ε/2 * S.row (v i) :=
    (Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hn x) (h₁ x)).trans ht
  have h₃ : ∑ x ∈ (S.panel (v i)).filter (fun x => ¬ε/2 ≤ W x), W x * response S.graph S.q S.a x ≤
      ε/2 * S.row (v i) := by
    rw [Arrival.row,Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
      (not_le.mp (Finset.mem_filter.mp hx).2).le (hn x)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
      mul_nonneg (half_pos hε).le (hn x)
  change ∑ x ∈ T, _ + _ ≤ _
  linarith only [h₂,h₃]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone
open Long.Cone.State (Window place potential green)
open Height.Wave (Space)
open scoped ENNReal Topology
open Long.Cone.Full (shift height Covers box_zero vertex_shift place_shift axial_pos)
open Bridge.Chain.Lattice (vertex vertex_nonneg)
open Threshold


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {S : Arrival} {m j : ℝ}
  {ω κ κ' : Space → ℝ} {p : Space}

def nearBox (n : ℕ) := box (8*2^n)

theorem on_window {f : Space → ℝ} (hf : Window f 8) (x : S.I)
    (hx : f (place n S.o (S.loc x)) ≠ 0) : x ∈ S.panel n := by
  refine mem_panel.mpr (Relative.Probe.frame_inside S.o n (Prediction.mem_region.mpr ?_))
  by_contra hn
  apply hx
  rw [place_shift]
  exact box_zero hf (L := 8) (by norm_num) hn

theorem Ready.sum_bound (hS : S.Ready 16 n) (u : Site) {K : S.I → ℝ} {F : Site → ℝ}
    (hF : ∀ z, 0 ≤ F z) (hz : ∀ z ∉ nearBox n, F z = 0)
    (hk : ∀ z ∉ S.panel n, K z = 0) (hu : ∀ z ∈ S.panel n, K z ≤ F (S.loc z-u)) :
    ∑ z, K z ≤ ∑ z ∈ nearBox n, F z := by
  classical
  have hinj : Set.InjOn (fun z => S.loc z-u) (↑(S.panel n)) :=
    fun _ hi _ hj he => hS.inj le_rfl hi hj (sub_left_inj.mp he)
  rw [← Finset.sum_subset (Finset.subset_univ (S.panel n)) (fun z _ h => hk z h)]
  refine (Finset.sum_le_sum hu).trans ?_
  have he : ∑ z ∈ S.panel n, F (S.loc z-u) =
      ∑ z ∈ (S.panel n).image (fun i => S.loc i-u), F z := (Finset.sum_image hinj).symm
  rw [he,← Finset.sum_filter_add_sum_filter_not _ (· ∈ nearBox n),
    Finset.sum_eq_zero (s := Finset.filter (· ∉ nearBox n) _) fun z h => hz z
      (Finset.mem_filter.mp h).2,add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun z h => (Finset.mem_filter.mp h).2)
    fun z _ _ => hF z

structure Capped (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ)
    (κ' : Space → ℝ) (j m : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  window : Window κ' 8
  leg : factor n * (∑ z ∈ nearBox n, κ' (place n 0 z) * twoPoint ν z) ≤
    j * (((2:ℝ)^n)^3 * axial ν (2^n))
  pair : factor n * (∑ y ∈ nearBox n, ∑ z ∈ nearBox n,
    κ' (place n 0 y) * κ' (place n 0 z) * vertex ν y z 0) ≤ height ν n m

theorem Capped.legs (h : Capped ν n κ' j m) (hc : Covers ω κ κ')
    (hS : S.Ready 16 n) (hB : S.Bounds ν n) (hω : Window ω 1) (hκ : Window κ 1)
    (hp : ‖p‖ ≤ 7) (x : S.I) (hx : shift p ω (place n S.o (S.loc x)) ≠ 0) :
    ∑ b, shift p κ (place n S.o (S.loc b)) * response S.graph S.q b x ≤
      j * (((2:ℝ)^n)^3 * axial ν (2^n)) := by
  have hx' := on_window (S := S) (f := shift p ω) (hω.moved hp (by norm_num)) x hx
  refine le_trans ?_ h.leg
  rw [Finset.mul_sum]
  refine hS.sum_bound (S.loc x)
    (fun z => mul_nonneg (factor_pos _).le (mul_nonneg (h.window.nonneg _) (twoPoint_nonneg h.free z)))
    (fun z hz => by rw [box_zero h.window (L := 8) (by norm_num) hz,zero_mul,mul_zero]) ?_ ?_
  · intro z hz
    rw [show shift p κ (place n S.o (S.loc z)) = 0 from by
      by_contra he
      exact hz (on_window (f := shift p κ) (hκ.moved hp (by norm_num)) z he),zero_mul]
  · intro z hz
    rw [mul_left_comm]
    exact mul_le_mul (hc.at S.o (S.loc x) (S.loc z) hx) (hB.upper z hz x hx')
      (response_nonneg ..) (h.window.nonneg _)

theorem Capped.pairs (h : Capped ν n κ' j m) (hc : Covers ω κ κ')
    (hS : S.Ready 16 n) (hB : S.Bounds ν n) (hω : Window ω 1) (hκ : Window κ 1)
    (hp : ‖p‖ ≤ 7) (x : S.I) (hx : shift p ω (place n S.o (S.loc x)) ≠ 0) :
    ∑ b, ∑ c, shift p κ (place n S.o (S.loc b)) * shift p κ (place n S.o (S.loc c)) *
      pairResponse S.graph S.q b c x ≤ height ν n m := by
  let F (y z : Site) :=
    factor n * (κ' (place n 0 y) * κ' (place n 0 z) * vertex ν y z 0)
  have hn (y z) : 0 ≤ F y z :=
    mul_nonneg (factor_pos _).le (mul_nonneg (mul_nonneg (h.window.nonneg _) (h.window.nonneg _))
      (vertex_nonneg h.free ..))
  have hz (y) (hy : y ∉ nearBox n) : κ' (place n 0 y) = 0 :=
    box_zero h.window (L := 8) (by norm_num) hy
  have hx' := on_window (S := S) (f := shift p ω) (hω.moved hp (by norm_num)) x hx
  have hk (z : S.I) (h : z ∉ S.panel n) : shift p κ (place n S.o (S.loc z)) = 0 := by
    by_contra he
    exact h (on_window (f := shift p κ) (hκ.moved hp (by norm_num)) z he)
  refine le_trans ?_ h.pair
  simp only [Finset.mul_sum]
  refine hS.sum_bound (S.loc x) (F := fun y => ∑ z ∈ nearBox n, F y z)
    (fun y => Finset.sum_nonneg fun z _ => hn _ _)
    (fun y hy => by simp [F,hz y hy]) (fun b hb => by simp [hk b hb]) ?_
  intro b hb
  refine hS.sum_bound (S.loc x) (hn _) (fun z h => by simp [F,hz z h])
    (fun c h => by simp [hk c h]) ?_
  intro c hh
  have hv : pairResponse S.graph S.q b c x ≤
      factor n * vertex ν (S.loc b-S.loc x) (S.loc c-S.loc x) 0 := by
    refine (hB.marked b hb c hh x hx').trans_eq ?_
    rw [← vertex_shift h.free (S.loc x) (S.loc b-S.loc x),add_sub_cancel,add_sub_cancel,add_zero]
  unfold F
  rw [mul_left_comm (factor n)]
  exact mul_le_mul (mul_le_mul (hc.at S.o _ _ hx) (hc.at S.o _ _ hx)
    (hκ.nonneg _) (h.window.nonneg _)) hv (pairResponse_nonneg _ hS.nonneg ..)
    (mul_nonneg (h.window.nonneg _) (h.window.nonneg _))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
