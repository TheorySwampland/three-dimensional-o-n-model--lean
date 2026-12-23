module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Polar

/-! The words are additive and homogeneous in each leg window, and the pair of two arms is nonnegative for two different windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t c : ℝ}
  {a a' b : Point 2 → ℝ} {x y z : Point 2}

theorem legs_smul (c : ℝ) (a b : Point 2 → ℝ) (x : Point 2) : legsValue ν U v (c • a) b x = c*legsValue ν U v a b x :=
  gaze_smul c

theorem pairing_smul (c : ℝ) (a b : Point 2 → ℝ) : pairing ν (U:Filter ι) v (c • a) b = c*pairing ν (U:Filter ι) v a b := by
  rw [pairing,pairing,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem cross_smul (c : ℝ) (a b : Point 2 → ℝ) (x y : Point 2) :
    crossValue ν U v (c • a) b x y = c*crossValue ν U v a b x y := by
  rw [crossValue,crossValue,gaze_smul,pairing_smul]; ring

theorem both_smul (c : ℝ) (a b : Point 2 → ℝ) (x y z : Point 2) :
    bothValue ν U v (c • a) b x y z = c*bothValue ν U v a b x y z := by
  rw [bothValue,bothValue,gaze_smul,legs_smul,legs_smul]; ring

variable (W : World ν η U v)
include W

theorem legs_add (ha : Leg t a) (ha' : Leg t a') (hb : Leg t b) (hx : ‖x‖ < t) :
    legsValue ν U v (a+a') b x = legsValue ν U v a b x+legsValue ν U v a' b x :=
  gaze_add ((good_legs W ha hb).integrable _ (spots_one hx)) ((good_legs W ha' hb).integrable _ (spots_one hx))

theorem pairing_add (ha : Leg t a) (ha' : Leg t a') (hb : Leg t b) :
    pairing ν (U:Filter ι) v (a+a') b = pairing ν (U:Filter ι) v a b+pairing ν (U:Filter ι) v a' b := by
  have h {c d : Point 2 → ℝ} (hc : Leg t c) (hd : Leg t d) : Integrable fun X : Fin 2 → Point 2 =>
      c (X 0)*d (X 1)*Harmonic.Pair.profile ν (U:Filter ι) v .magnetic (X 0-X 1) := by
    obtain ⟨M,L,hB⟩ := hc.bump_pair hd
    exact (legPair_limit W.joint W.pos.le hc.continuous hd.continuous (Nat.cast_nonneg L) (hB 0).support (hB 1).support).1
  rw [pairing,pairing,pairing,← integral_add (h ha hb) (h ha' hb)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [Pi.add_apply]
  ring

theorem cross_add (ha : Leg t a) (ha' : Leg t a') (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hxy : x ≠ y) :
    crossValue ν U v (a+a') b x y = crossValue ν U v a b x y+crossValue ν U v a' b x y := by
  have hs := spots_two hx hy hxy
  rw [crossValue,crossValue,crossValue,gaze_add ((good_cross W ha hb).integrable _ hs)
    ((good_cross W ha' hb).integrable _ hs),pairing_add W ha ha' hb]
  ring

theorem both_add (ha : Leg t a) (ha' : Leg t a') (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hz : ‖z‖ < t)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    bothValue ν U v (a+a') b x y z = bothValue ν U v a b x y z+bothValue ν U v a' b x y z := by
  have hs := spots_three hx hy hz h₁ h₂ h₃
  rw [bothValue,bothValue,bothValue,gaze_add ((good_both W ha hb).integrable _ hs)
    ((good_both W ha' hb).integrable _ hs),legs_add W ha ha' hb hy,legs_add W ha ha' hb hz]
  ring

theorem both_square (ha : Leg t a) (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hz : ‖z‖ < t)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) : bothValue ν U v (a+b) (a+b) x y z =
      bothValue ν U v a a x y z+bothValue ν U v b b x y z+2*bothValue ν U v a b x y z := by
  rw [both_add W ha hb (ha.add hb) hx hy hz h₁ h₂ h₃,both_comm (a+b) a,both_comm (a+b) b,
    both_add W ha hb ha hx hy hz h₁ h₂ h₃,both_add W ha hb hb hx hy hz h₁ h₂ h₃,both_comm a b]
  ring

/-- The pair of two arms is nonnegative. -/
theorem both_nonneg (ha : Leg t a) (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hz : ‖z‖ < t)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) : 0 ≤ bothValue ν U v a b x y z := by
  by_contra! hn
  have hm₀ : ((x,y,z) : Point 2 × Point 2 × Point 2) ∈ {p : Point 2 × Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧
    ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} := ⟨hx,hy,hz,h₁,h₂,h₃⟩
  have hc := (continuous_both W ha hb).continuousAt (three_open.mem_nhds hm₀)
  obtain ⟨ρ₀,hρ₀,hh⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hc _ (half_pos (neg_pos.mpr hn)))
  let D := min (dist x y) (min (dist x z) (dist y z))
  have hD : 0 < D := lt_min (dist_pos.mpr h₁) (lt_min (dist_pos.mpr h₂) (dist_pos.mpr h₃))
  let m := max ‖x‖ (max ‖y‖ ‖z‖)
  have hm : m < t := max_lt hx (max_lt hy hz)
  let r := (t+m)/2
  have hr : r < t := by change (t+m)/2 < t; linarith only [hm]
  let ρ := min (ρ₀/2) (min ((t-m)/2) (D/4))
  have hρ : 0 < ρ := lt_min (half_pos hρ₀) (lt_min (by linarith only [hm]) (by linarith only [hD]))
  have ρ₁ : ρ ≤ ρ₀/2 := min_le_left ..
  have ρ₂ : ρ ≤ (t-m)/2 := (min_le_right ..).trans (min_le_left ..)
  have ρ₃ : ρ ≤ D/4 := (min_le_right ..).trans (min_le_right ..)
  have D₁ : D ≤ dist x y := min_le_left ..
  have D₂ : D ≤ dist x z := (min_le_right ..).trans (min_le_left ..)
  have D₃ : D ≤ dist y z := (min_le_right ..).trans (min_le_right ..)
  have hxr : ‖x‖+ρ ≤ r := by change _ ≤ (t+m)/2; linarith only [ρ₂,(le_max_left .. : ‖x‖ ≤ m)]
  have hyr : ‖y‖+ρ ≤ r := by
    change _ ≤ (t+m)/2; linarith only [ρ₂,((le_max_left ..).trans (le_max_right ..) : ‖y‖ ≤ m)]
  have hzr : ‖z‖+ρ ≤ r := by
    change _ ≤ (t+m)/2; linarith only [ρ₂,((le_max_right ..).trans (le_max_right ..) : ‖z‖ ≤ m)]
  obtain ⟨π,hπ⟩ := exists_peak x hρ
  obtain ⟨φ,hφ⟩ := exists_peak y hρ
  obtain ⟨φ',hφ'⟩ := exists_peak z hρ
  have far {X w : Point 2} (hw : D ≤ dist x w) (hX : ‖X-x‖ ≤ ρ) : D/4+ρ ≤ dist w X := by
    have := dist_triangle x X w
    rw [← dist_eq_norm,dist_comm] at hX
    rw [dist_comm w X]
    linarith only [this,hX,ρ₃,hw,hD]
  have hπx (X : Point 2) (hX : π X ≠ 0) : ‖X-x‖ ≤ ρ := (hπ.near X hX).le
  have mark {X : Point 2} (hX : ‖X-x‖ ≤ ρ) : Around r (D/4) X φ ∧ Around r (D/4) X φ' :=
    ⟨hφ.around hyr (far D₁ hX),hφ'.around hzr (far D₂ hX)⟩
  let ψ : ℕ → Point 2 → ℝ := fun k => if k = 0 then φ else if k = 1 then φ' else φ+φ'
  have hψ (k : ℕ) {X : Point 2} (hX : ‖X-x‖ ≤ ρ) : Around r (D/4) X (ψ k) := by
    simp only [ψ]
    split_ifs
    exacts [(mark hX).1,(mark hX).2,(mark hX).1.add (mark hX).2]
  have hab := ha.add hb
  have C : Cast t r (D/4) π ![a,b,a+b] ψ := by
    refine ⟨hr,by positivity,hπ.continuous,hπ.nonneg,hπ.nonzero,fun X hX => ?_,fun p => ?_,fun k X hX =>
      hψ k (hπx X hX),?_⟩
    · linarith only [norm_le_norm_add_norm_sub' X x,hπx X hX,hxr]
    · fin_cases p; exacts [ha,hb,hab]
    · have h₀ : ‖x-x‖ ≤ ρ := by rw [sub_self,norm_zero]; exact hρ.le
      obtain ⟨M,L,hB⟩ := common_bump (p := ![φ,φ',φ+φ']) fun j => by
        fin_cases j; exacts [(mark h₀).1.bump,(mark h₀).2.bump,((mark h₀).1.add (mark h₀).2).bump]
      refine ⟨M,L,fun k => ?_⟩
      simp only [ψ]
      split_ifs
      exacts [hB 0,hB 1,hB 2]
  obtain ⟨X,N,hX,hN,_,hM⟩ := argue W C
  have hXρ : ‖X-x‖ ≤ ρ := closure_minimal (s := Function.support π) (t := {X | ‖X-x‖ ≤ ρ}) hπx
    (isClosed_le (by fun_prop) continuous_const) hX
  have hXt : ‖X‖ < t := by linarith only [norm_le_norm_add_norm_sub' X x,hXρ,hxr,hr]
  obtain ⟨f₁,f₂⟩ := mark hXρ
  have hD' : 0 < D/4 := by positivity
  have hsep (Y Z : Point 2) (hY : φ Y ≠ 0) (hZ : φ' Z ≠ 0) : D/4 ≤ dist Y Z := by
    have k₁ := hφ.near Y hY
    have k₂ := hφ'.near Z hZ
    rw [← dist_eq_norm] at k₁ k₂
    have := dist_triangle4 y Y Z z
    rw [dist_comm y Y] at this
    linarith only [this,k₁,k₂,ρ₃,D₃,hD]
  -- the mixed term in the marks
  have polar (p : Fin 3) (hp : Leg t (![a,b,a+b] p)) :
      N.arms p p 0 1 = splitMass ν U v φ φ' (![a,b,a+b] p) (![a,b,a+b] p) X/16 := by
    have k₁ := hM.mark_add 0 1 2 (by simp [ψ]) p p 2
    have k₂ := hM.mark_add 0 1 2 (by simp [ψ]) p p 0
    have k₃ := hM.mark_add 0 1 2 (by simp [ψ]) p p 1
    rw [hN.arms_comm p p 0 2,hN.arms_comm p p 1 2,k₂,k₃,hN.arms_comm p p 1 0] at k₁
    have e₀ := hM.arms p 0
    have e₁ := hM.arms p 1
    have e₂ := hM.arms p 2
    have k₄ := bothMass_polar W f₁ f₂ hp hD' hr hXt hsep
    change N.arms p p 0 0 = bothMass ν U v φ (![a,b,a+b] p) X/16 at e₀
    change N.arms p p 1 1 = bothMass ν U v φ' (![a,b,a+b] p) X/16 at e₁
    change N.arms p p 2 2 = bothMass ν U v (φ+φ') (![a,b,a+b] p) X/16 at e₂
    rw [e₂,e₀,e₁,k₄] at k₁
    linarith only [k₁]
  have p₀ := polar 0 ha
  have p₁ := polar 1 hb
  have p₂ := polar 2 hab
  have l₁ := hM.leg_add 0 1 2 rfl 2 0 1
  have l₂ := hM.leg_add 0 1 2 rfl 0 1 0
  have l₃ := hM.leg_add 0 1 2 rfl 1 1 0
  rw [hN.arms_comm 0 2 0 1,hN.arms_comm 1 2 0 1,l₂,l₃,hN.arms_comm 0 0 1 0,hN.arms_comm 1 1 1 0] at l₁
  have n₁ := hN.arms 1 0 1 0
  have n₂ := hN.arms 0 1 1 0
  change N.arms 0 0 0 1 = splitMass ν U v φ φ' a a X/16 at p₀
  change N.arms 1 1 0 1 = splitMass ν U v φ φ' b b X/16 at p₁
  change N.arms 2 2 0 1 = splitMass ν U v φ φ' (a+b) (a+b) X/16 at p₂
  have prod {c d : Point 2 → ℝ} (hc : Leg t c) (hd : Leg t d) : splitMass ν U v φ φ' c d X =
      ∫ p : Point 2 × Point 2, φ p.1*(φ' p.2*bothValue ν U v c d X p.1 p.2) ∂volume.prod volume := by
    rw [splitMass,integral_prod _ (split_part W f₁ f₂ hc hd hD' hr hXt hsep)]
    exact integral_congr_ae (.of_forall fun y => (integral_const_mul (φ y) fun z => φ' z*bothValue ν U v c d X y z).symm)
  have iₐ := split_part W f₁ f₂ ha ha hD' hr hXt hsep
  have i_b := split_part W f₁ f₂ hb hb hD' hr hXt hsep
  have iₘ := split_part W f₁ f₂ ha hb hD' hr hXt hsep
  have iₛ : Integrable (fun p : Point 2 × Point 2 => φ p.1*(φ' p.2*bothValue ν U v a a X p.1 p.2)+
      φ p.1*(φ' p.2*bothValue ν U v b b X p.1 p.2)) (volume.prod volume) := iₐ.add i_b
  have hsum : splitMass ν U v φ φ' (a+b) (a+b) X = splitMass ν U v φ φ' a a X+splitMass ν U v φ φ' b b X +
      2*splitMass ν U v φ φ' a b X := by
    rw [prod hab hab,prod ha ha,prod hb hb,prod ha hb,← integral_const_mul,← integral_add iₐ i_b,
      ← integral_add iₛ (iₘ.const_mul 2)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    by_cases g₁ : φ p.1 = 0
    · simp only [g₁,zero_mul,mul_zero,add_zero]
    by_cases g₂ : φ' p.2 = 0
    · simp only [g₂,zero_mul,mul_zero,add_zero]
    have ne {u w : Point 2} (h : D/4 ≤ dist u w) : u ≠ w := fun h₀ => by
      rw [h₀,dist_self] at h; linarith only [h,hD]
    rw [both_square W ha hb hXt ((f₁.inside _ g₁).trans_lt hr) ((f₂.inside _ g₂).trans_lt hr)
      (ne (f₁.away _ g₁)).symm (ne (f₂.away _ g₂)).symm (ne (hsep _ _ g₁ g₂))]
    ring
  have hupper : splitMass ν U v φ φ' a b X ≤ bothValue ν U v a b x y z/2 := by
    have hi : Integrable (fun p : Point 2 × Point 2 => φ p.1*φ' p.2) (volume.prod volume) :=
      hφ.integrable.mul_prod hφ'.integrable
    have h₄ : ∫ p : Point 2 × Point 2, φ p.1*φ' p.2 ∂volume.prod volume = 1 := by
      rw [integral_prod_mul,hφ.mass,hφ'.mass,one_mul]
    rw [prod ha hb]
    refine (integral_mono iₘ (hi.mul_const (bothValue ν U v a b x y z/2)) fun p => ?_).trans_eq (by
      rw [integral_mul_const,h₄,one_mul])
    change φ p.1*(φ' p.2*bothValue ν U v a b X p.1 p.2) ≤ φ p.1*φ' p.2*(bothValue ν U v a b x y z/2)
    by_cases g₁ : φ p.1 = 0
    · simp only [g₁,zero_mul,le_refl]
    by_cases g₂ : φ' p.2 = 0
    · simp only [g₂,zero_mul,mul_zero,le_refl]
    have h₅ := hh (y := (X,p.1,p.2)) (by
      rw [Prod.dist_eq,Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ ?_)
      · change dist X x < ρ₀
        rw [dist_eq_norm]; linarith only [hXρ,ρ₁,hρ₀]
      · change dist p.1 y < ρ₀
        rw [dist_eq_norm]; linarith only [hφ.near _ g₁,ρ₁,hρ₀]
      · change dist p.2 z < ρ₀
        rw [dist_eq_norm]; linarith only [hφ'.near _ g₂,ρ₁,hρ₀])
    rw [Real.dist_eq] at h₅
    change |bothValue ν U v a b X p.1 p.2-bothValue ν U v a b x y z| < _ at h₅
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hφ'.nonneg _)) (hφ.nonneg _)
    linarith only [(abs_lt.mp h₅).2]
  linarith only [l₁,n₁,n₂,p₀,p₁,p₂,hsum,hupper,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
