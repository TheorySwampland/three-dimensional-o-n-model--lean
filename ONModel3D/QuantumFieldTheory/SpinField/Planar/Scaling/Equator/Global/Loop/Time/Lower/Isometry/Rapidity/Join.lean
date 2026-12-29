module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Face
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-! Join the four signed axial charts on a bounded complex rapidity disc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open Filter Set

def Fits (L s : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ L+1 →
    (1/2 ≤ |(cosine z).re| ∨ 1/2 ≤ |(sine z).re|) ∧
    (1/4 ≤ |(cosine z).re| → s*|(sine z).im| < |(cosine z).re|) ∧
    (1/4 ≤ |(sine z).re| → s*|(cosine z).im| < |(sine z).re|)

private def coord (b : Bool) (z : ℂ) : ℂ := if b then sine z else cosine z

private def choose (z : ℂ) : Bool := decide (|(cosine z).re| < |(sine z).re|)

private def sign (z : ℂ) : Bool := decide (z.re < 0)

private def read (F G : Bool → Chart) (b e : Bool) (z : ℂ) : ℂ :=
  (if b then G else F) e (turn e (coord b z)) (turn e (coord (!b) z))

private theorem coord_entire (b : Bool) : Differentiable ℂ (coord b) := by
  cases b
  · exact Complex.differentiable_cosh
  · exact Complex.differentiable_sinh.const_mul (-Complex.I)

private theorem turn_sign_re (z : ℂ) : (turn (sign z) z).re = |z.re| := by
  by_cases h : z.re < 0
  · simp [sign,h,abs_of_neg h]
  · simp [sign,h,abs_of_nonneg (le_of_not_gt h)]

private theorem choose_margin {L s : ℝ} (hfit : Fits L s) {z : ℂ} (hz : ‖z‖ ≤ L+1) :
    1/2 ≤ (turn (sign (coord (choose z) z)) (coord (choose z) z)).re := by
  rw [turn_sign_re]
  by_cases h : |(cosine z).re| < |(sine z).re|
  · simpa [choose,coord,h] using (hfit z hz).1.elim (fun hc => hc.trans h.le) id
  · simpa [choose,coord,h] using (hfit z hz).1.elim id (fun hs => hs.trans (le_of_not_gt h))

private theorem abs_turn_re (e : Bool) (z : ℂ) : |(turn e z).re| = |z.re| := by
  cases e <;> simp

private theorem margin_bound {s L : ℝ} {z : ℂ} (hfit : Fits L s) (hz : ‖z‖ ≤ L+1)
    (b e : Bool) (h : 1/4 ≤ (turn e (coord b z)).re) :
    s*|(turn e (coord (!b) z)).im| < (turn e (coord b z)).re := by
  have ha : |(coord b z).re| = (turn e (coord b z)).re :=
    (abs_turn_re e _).symm.trans (abs_of_nonneg (by linarith only [h]))
  rw [abs_turn_im,← ha]
  rw [← ha] at h
  cases b
  · exact (hfit z hz).2.1 h
  · exact (hfit z hz).2.2 h

private theorem read_bound {s L : ℝ} {z : ℂ} (hfit : Fits L s) (hz : ‖z‖ ≤ L+1)
    {F G : Bool → Chart} (hF : ∀ e, Face s (F e)) (hG : ∀ e, Face s (G e))
    (b e : Bool) (h : 1/4 ≤ (turn e (coord b z)).re) : ‖read F G b e z‖ ≤ 1 := by
  have hm := (margin_bound hfit hz b e h).le
  cases b
  · exact (hF e).bound _ _ hm
  · exact (hG e).bound _ _ hm

private theorem read_entire {s : ℝ} {F G : Bool → Chart}
    (hF : ∀ e, Face s (F e)) (hG : ∀ e, Face s (G e)) (b e : Bool) :
    Differentiable ℂ (read F G b e) := by
  have hc (a : Bool) : Differentiable ℂ (fun z => turn e (coord a z)) :=
    (turn_entire e).comp (coord_entire a)
  cases b
  · exact (hF e).entire _ _ (hc false) (hc true)
  · exact (hG e).entire _ _ (hc true) (hc false)

private theorem turn_margin {u v : ℂ} {e : Bool} (hu : 1/2 ≤ (turn e u).re)
    (hv : |v.re-u.re| < 1/4) : 1/4 ≤ (turn e v).re := by
  have h := abs_lt.mp hv
  cases e <;> simp at hu ⊢ <;> linarith only [hu,h.1,h.2]

private theorem turn_unique {z : ℂ} {e d : Bool} (he : 1/4 ≤ (turn e z).re)
    (hd : 1/4 ≤ (turn d z).re) : e = d := by
  cases e <;> cases d <;> simp at he hd ⊢ <;> linarith only [he,hd]

private theorem radius (L : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z : ℂ, ‖z‖ < L →
      ∀ w ∈ Metric.closedBall z ρ, ‖w‖ ≤ L+1 ∧
        ∀ b : Bool, |(coord b w).re-(coord b z).re| < 1/4 := by
  let p := fun z : ℂ => ((cosine z).re,(sine z).re)
  have hp : Continuous p := by
    exact (Complex.continuous_re.comp (coord_entire false).continuous).prodMk
      (Complex.continuous_re.comp (coord_entire true).continuous)
  have hu := (isCompact_closedBall (0:ℂ) (L+1)).uniformContinuousOn_of_continuous hp.continuousOn
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (1/4) (by norm_num)
  let ρ := min (δ/2) (1/2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ₁ : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ρ,hρ,hρ₁,?_⟩
  intro z hz w hw
  have hw' : ‖w‖ ≤ L+1 := (norm_le_norm_add_const_of_dist_le hw).trans
    (add_le_add hz.le hρ₁.le)
  have hc := hclose w (by simpa [Metric.mem_closedBall,dist_zero_right] using hw')
    z (by simpa [Metric.mem_closedBall,dist_zero_right] using hz.le.trans (le_add_of_nonneg_right zero_le_one))
    (hw.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  simp only [p,Prod.dist_eq,Real.dist_eq,max_lt_iff] at hc
  refine ⟨hw',fun b => ?_⟩
  cases b
  · exact hc.1
  · exact hc.2

private def chartPair (e d : Bool) (z : ℂ) : ℂ × ℂ := (turn e (cosine z),turn d (sine z))

private def common (L : ℝ) (e d : Bool) : Set ℂ :=
  Metric.closedBall 0 (L+1) ∩ {z | 1/4 ≤ (turn e (cosine z)).re} ∩
    {z | 1/4 ≤ (turn d (sine z)).re}

private def overlapTarget (L : ℝ) : Set (ℂ × ℂ) :=
  ⋃ e : Bool, ⋃ d : Bool, chartPair e d '' common L e d

private theorem compact_overlap (L : ℝ) : IsCompact (overlapTarget L) := by
  refine isCompact_iUnion fun e => isCompact_iUnion fun d => ?_
  have hc := (turn_entire e).continuous.comp (coord_entire false).continuous
  have hs := (turn_entire d).continuous.comp (coord_entire true).continuous
  exact (((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (Complex.continuous_re.comp hc))).inter_right
      (isClosed_le continuous_const (Complex.continuous_re.comp hs))).image (hc.prodMk hs)

private theorem overlap_shared {L s : ℝ} (hframe : Fits L s) {p : ℂ × ℂ}
    (hp : p ∈ overlapTarget L) : shared s p.1 p.2 := by
  obtain ⟨e,hp⟩ := mem_iUnion.mp hp
  obtain ⟨d,z,⟨⟨hz,he⟩,hd⟩,rfl⟩ := mem_iUnion.mp hp
  have hz' : ‖z‖ ≤ L+1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  constructor
  · simpa [chartPair,coord] using margin_bound hframe hz' false e he
  · simpa [chartPair,coord] using margin_bound hframe hz' true d hd

theorem join {L s δ : ℝ} (_hL : 1 < L) (hs : 1 ≤ s) (hδ : 0 < δ)
    (hframe : Fits L s) :
    ∃ ρ γ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ F G : Bool → Chart, (∀ e, Face s (F e)) → (∀ d, Face s (G d)) →
        Consistent δ N F G → ∃ f : ℂ → ℂ,
        (∀ z : ℂ, |(sine z).re| < (cosine z).re → f z = F false (cosine z) (sine z)) ∧
        (∀ z : ℂ, ‖z‖ ≤ L+ρ → ‖f z‖ ≤ 1) ∧
        (∀ z : ℂ, ‖z‖ < L → ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
          ∀ w ∈ Metric.closedBall z ρ, ‖f w-g w‖ ≤ Real.exp (-γ*(N:ℝ))) := by
  obtain ⟨ρ,hρ,hρ₁,hclose⟩ := radius L
  obtain ⟨γ,hγ,hcomp⟩ := adjacent (zero_lt_one.trans_le hs) hδ (compact_overlap L)
    (fun _ hp => overlap_shared hframe hp)
  refine ⟨ρ,γ,hρ,hρ₁,hγ,?_⟩
  filter_upwards [hcomp] with N hN F G hF hG hFG
  let sel := fun z => sign (coord (choose z) z)
  let f := fun z => read F G (choose z) (sel z) z
  refine ⟨f,?_,?_,?_⟩
  · intro z hz
    have hc : 0 < (cosine z).re := (abs_nonneg _).trans_lt hz
    have hchoose : ¬ |(cosine z).re| < |(sine z).re| := by
      rw [abs_of_pos hc]
      exact hz.asymm
    simp [f,sel,read,choose,coord,sign,hchoose,le_of_not_gt hchoose,hc.not_gt]
  · intro z hz
    have hz' := hz.trans (add_le_add_right hρ₁.le L)
    exact read_bound hframe hz' hF hG (choose z) (sel z)
      ((by norm_num : (1/4:ℝ) ≤ 1/2).trans (choose_margin hframe hz'))
  · intro z hz
    refine ⟨read F G (choose z) (sel z),read_entire hF hG _ _,?_⟩
    intro w hw
    obtain ⟨hw',hnear⟩ := hclose z hz w hw
    have hz' : ‖z‖ ≤ L+1 := hz.le.trans (le_add_of_nonneg_right zero_le_one)
    have hzw : 1/4 ≤ (turn (sel z) (coord (choose z) w)).re :=
      turn_margin (choose_margin hframe hz') (hnear (choose z))
    have hww : 1/4 ≤ (turn (sel w) (coord (choose w) w)).re :=
      (by norm_num : (1/4:ℝ) ≤ 1/2).trans (choose_margin hframe hw')
    have hcross (e d : Bool) (he : 1/4 ≤ (turn e (cosine w)).re) (hd : 1/4 ≤ (turn d (sine w)).re) :
        ‖read F G false e w-read F G true d w‖ ≤ Real.exp (-γ*(N:ℝ)) := by
      have hwC : w ∈ common L e d :=
        ⟨⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hw',he⟩,hd⟩
      have hm : chartPair e d w ∈ overlapTarget L :=
        mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨d,⟨w,hwC,rfl⟩⟩⟩
      have hc := hN F G hF hG hFG e d _ hm
      have ht : turn e (turn d (turn e (cosine w))) = turn d (cosine w) := by
        rw [turn_comm d e,turn_turn]
      simpa [chartPair,read,coord,ht] using hc
    change ‖read F G (choose w) (sel w) w-read F G (choose z) (sel z) w‖ ≤ _
    generalize hwaxis : choose w = b at hww ⊢
    generalize hzaxis : choose z = c at hzw ⊢
    cases b <;> cases c
    · rw [turn_unique hww hzw,sub_self,norm_zero]
      exact (Real.exp_pos _).le
    · exact hcross (sel w) (sel z) hww hzw
    · rw [norm_sub_rev]
      exact hcross (sel z) (sel w) hzw hww
    · rw [turn_unique hww hzw,sub_self,norm_zero]
      exact (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
