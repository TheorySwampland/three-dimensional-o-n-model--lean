module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.MirroredBox
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Vicinity

/-! The mirrored pair of marks at two points is a positive form in symmetric leg windows, and crossed marks follow rotations of the windows. The averages concentrate at the two points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap walk_nonneg weigh_nonneg)
open Marks (powerTime dose ensemble dose_nonneg dose_cont ensemble_integrable ensemble_bound)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ ψ b : Point 2 → ℝ} {y z : Point 2}
open Harmonic.Pair (axisPoint)
variable {a : Bool → Point 2 → ℝ} {f g : Point 2 → ℝ}

theorem folded_sub (p q : Point 2) : fold (p-q) = fold p-fold q := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [fold]; ring
  · simp [fold,Function.update_of_ne hi]

theorem folded_axis (s : ℝ) : fold (axisPoint s) = axisPoint (-s) := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [fold,axisPoint]
  · simp [fold,axisPoint,Function.update_of_ne hi,Pi.single_eq_of_ne hi]

theorem comb_integral {K : Type} [Fintype K] (c : K → ℝ) {G : K → Point 2 → ℝ} (hi : ∀ k, Integrable (G k)) :
    ∑ k, c k*∫ X, G k X = ∫ X, ∑ k, c k*G k X := by
  rw [integral_finsetSum _ fun k _ => (hi k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

variable (W : World ν η U v)
include W

/-- The positive form of the averages at two mirrored points. -/
theorem mirrored_point {s : ℝ} (ha : ∀ p, Leg t (a p)) (he : ∀ p q, a p (fold q) = a p q) (hz : ∑ p, a p ≠ 0) (hs : 0 < s)
    (hs' : s < t) (d : Bool → ℝ) :
    0 ≤ ∑ k : Bool × Bool, d k.1*d k.2*crossValue ν U v (a k.1) (a k.2) (axisPoint s) (axisPoint (-s)) := by
  by_contra! hn
  let x := axisPoint s
  let y := axisPoint (-s)
  let H : Point 2 → Point 2 → ℝ := fun X Y => ∑ k : Bool × Bool, d k.1*d k.2*crossValue ν U v (a k.1) (a k.2) X Y
  change H x y < 0 at hn
  have hx : ‖x‖ = s := by rw [axis_norm,abs_of_pos hs]
  have hy : ‖y‖ = s := by rw [axis_norm,abs_neg,abs_of_pos hs]
  have hxy : x ≠ y := fun h => by
    have := congrFun h 0
    simp only [x,y,axisPoint,Pi.single_eq_same] at this
    linarith only [this,hs]
  have hH : ContinuousOn (fun p : Point 2 × Point 2 => H p.1 p.2) {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} :=
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (continuous_cross W (ha k.1) (ha k.2))
  have hc := hH.continuousAt (x := (x,y)) (two_open.mem_nhds ⟨by rwa [hx],by rwa [hy],hxy⟩)
  obtain ⟨ρ₀,hρ₀,hh⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds (show H x y < H x y/2 by linarith only [hn])))
  let ρ := min ρ₀ (min ((t-s)/2) (s/2))
  have hρ : 0 < ρ := by
    have := sub_pos.mpr hs'
    positivity
  have ρ₁ : ρ ≤ ρ₀ := min_le_left ..
  have ρ₂ : ρ ≤ (t-s)/2 := (min_le_right ..).trans (min_le_left ..)
  have ρ₃ : ρ ≤ s/2 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨π,hπ⟩ := exists_peak x hρ
  let φ : Point 2 → ℝ := fun q => π (fold q)
  let r := (t+s)/2
  have hr : r < t := by change (t+s)/2 < t; linarith only [hs']
  have hπs : Spread r π := ⟨hπ.continuous,hπ.nonneg,fun X hX => by
    change _ ≤ (t+s)/2
    linarith only [norm_le_norm_add_norm_sub' X x,hπ.near X hX,hx,ρ₂]⟩
  have hφs : Spread r φ := ⟨hπ.continuous.comp continuous_folded,fun q => hπ.nonneg (fold q),fun q hq => by
    rw [← norm_folded]; exact hπs.inside _ hq⟩
  have first (X : Point 2) (hX : π X ≠ 0) : s/2 ≤ X 0 := by
    have h₁ := (norm_le_pi_norm (X-x) 0).trans (hπ.near X hX).le
    rw [Real.norm_eq_abs,Pi.sub_apply,show x 0 = s by simp [x,axisPoint]] at h₁
    linarith only [(abs_le.mp h₁).1,ρ₃]
  have hf : Far s π φ := fun X Y hX hY => by
    have h₁ := first X hX
    have h₂ := first _ hY
    rw [show fold Y 0 = -Y 0 by simp [fold]] at h₂
    have h₃ := norm_le_pi_norm (X-Y) 0
    rw [Real.norm_eq_abs,Pi.sub_apply] at h₃
    rw [dist_eq_norm]
    linarith only [h₁,h₂,h₃,le_abs_self (X 0-Y 0)]
  have hφn (Y : Point 2) (hY : φ Y ≠ 0) : ‖Y-y‖ < ρ := by
    have h := hπ.near _ hY
    rwa [← norm_folded,folded_sub,folded_twice,folded_axis] at h
  have key := mirrored_average W hπs hπ.nonzero hf (fun q hq => by linarith only [first q hq,hs]) ha he hz hr hs d
  have hi (k : Bool × Bool) : Integrable fun X => π X*∫ Y, φ Y*crossValue ν U v (a k.1) (a k.2) X Y := by
    have C := cast hπs hπ.nonzero hφs hφs (ha k.1) (ha k.2) hf hf hr hs
    exact C.integrable fun X hX => continuousAt_seq fun Y hY =>
      (cross_mass W (ha k.1) (ha k.2) (C.mark_closed hX 0) hr hs ((C.closed hX).trans_lt hr)).2 Y hY
  have hφi : Integrable φ := hφs.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0:Point 2) r) fun X hX => by
      by_contra h₀
      exact hX (mem_closedBall_zero_iff.mpr (hφs.inside X h₀)))
  have hφ₀ : 0 < ∫ Y, φ Y := by
    obtain ⟨q,hq⟩ : ∃ q, π q ≠ 0 := by
      by_contra! h₀
      exact hπ.nonzero (funext h₀)
    refine hφs.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.intro
      (isCompact_closedBall (0:Point 2) r) fun X hX => ?_) hφs.nonneg (x := fold q) ?_
    · by_contra h₀
      exact hX (mem_closedBall_zero_iff.mpr (hφs.inside X h₀))
    · change π (fold (fold q)) ≠ 0
      rwa [folded_twice]
  have total : ∑ k : Bool × Bool, d k.1*d k.2*(∫ X, π X*∫ Y, φ Y*crossValue ν U v (a k.1) (a k.2) X Y) =
      ∫ X, π X*∑ k : Bool × Bool, d k.1*d k.2*∫ Y, φ Y*crossValue ν U v (a k.1) (a k.2) X Y := by
    refine (comb_integral (fun k : Bool × Bool => d k.1*d k.2) hi).trans (integral_congr_ae (.of_forall fun X => ?_))
    simp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm ..
  have hsum : Integrable fun X => π X*∑ k : Bool × Bool, d k.1*d k.2*∫ Y, φ Y*crossValue ν U v (a k.1) (a k.2) X Y := by
    have := integrable_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) => (hi k).const_mul (d k.1*d k.2)
    refine this.congr (.of_forall fun X => ?_)
    simp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have upper : ∫ X, π X*∑ k : Bool × Bool, d k.1*d k.2*(∫ Y, φ Y*crossValue ν U v (a k.1) (a k.2) X Y) ≤
      (∫ Y, φ Y)*(H x y/2) := by
    refine (integral_mono hsum (hπ.integrable.mul_const ((∫ Y, φ Y)*(H x y/2))) fun X => ?_).trans_eq (by
      rw [integral_mul_const,hπ.mass,one_mul])
    simp only
    by_cases hX : π X = 0
    · rw [hX,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hπ.nonneg X)
    have hA := hφs.around hf hX
    have hXt := (hπs.inside X hX).trans_lt hr
    have i₁ (k : Bool × Bool) : Integrable fun Y => φ Y*crossValue ν U v (a k.1) (a k.2) X Y :=
      (window_limit (F := crossValue ν U v (a k.1) (a k.2)) (continuous_cross W (ha k.1) (ha k.2)) hA hr hs hXt
        (tendsto_const_nhds (f := atTop))).1
    have i₂ : Integrable fun Y => φ Y*H X Y := (window_limit (F := H) hH hA hr hs hXt (tendsto_const_nhds (f := atTop))).1
    have e : ∑ k : Bool × Bool, d k.1*d k.2*(∫ Y, φ Y*crossValue ν U v (a k.1) (a k.2) X Y) = ∫ Y, φ Y*H X Y := by
      refine (comb_integral (fun k : Bool × Bool => d k.1*d k.2) i₁).trans (integral_congr_ae (.of_forall fun Y => ?_))
      simp only [H]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm ..
    rw [e,← integral_mul_const]
    refine integral_mono i₂ (hφi.mul_const _) fun Y => ?_
    simp only
    by_cases hY : φ Y = 0
    · rw [hY,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left (hh (y := (X,Y)) ?_).le (hφs.nonneg Y)
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt ((hπ.near X hX).trans_le ρ₁) ((hφn Y hY).trans_le ρ₁)
  change 0 ≤ ∑ k : Bool × Bool, d k.1*d k.2*(∫ X, π X*∫ Y, φ Y*crossValue ν U v (a k.1) (a k.2) X Y) at key
  rw [total] at key
  have := mul_neg_of_pos_of_neg hφ₀ (show H x y/2 < 0 by linarith only [hn])
  linarith only [key,upper,this]

/-- The readings of the scaling limit follow rotations and have a positive mirrored pair of marks. -/
theorem lawful_mirrored : Mirrored (limitField ν U v t) t := by
  refine ⟨fun f g Q hQ _ _ _ _ y hy hy' => ?_,fun f g s hf hg ef eg hs hs' u w => ?_⟩
  · have ht : 0 < t := (norm_nonneg y).trans_lt hy
    have h₀ : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
    by_cases hz : y = 0
    · rw [hz,Matrix.mulVec_zero,field_n_off fun h => h.2.2 rfl,field_n_off fun h => h.2.2 rfl]
    have hz' : (0:Point 2) ≠ Q.mulVec y := fun h => hz (by
      have := congrArg Q.transpose.mulVec h
      rw [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec,Matrix.mulVec_zero] at this
      exact this.symm)
    rw [field_n h₀ hy (Ne.symm hz),field_n h₀ hy' hz',cross_turn W hQ f g (Ne.symm hz),Matrix.mulVec_zero]
  · have n₁ : ‖axisPoint s‖ < t := by rwa [axis_norm,abs_of_pos hs]
    have n₂ : ‖axisPoint (-s)‖ < t := by rwa [axis_norm,abs_neg,abs_of_pos hs]
    have hne : axisPoint s ≠ axisPoint (-s) := fun h => by
      have := congrFun h 0
      simp only [axisPoint,Pi.single_eq_same] at this
      linarith only [this,hs]
    rw [symmetric_n W f f (axisPoint (-s)),symmetric_n W f g (axisPoint (-s)),symmetric_n W g f (axisPoint (-s)),
      symmetric_n W g g (axisPoint (-s)),field_n n₁ n₂ hne,field_n n₁ n₂ hne,field_n n₁ n₂ hne,field_n n₁ n₂ hne]
    by_cases hz : f+g = 0
    · have hf₀ : f = (0:ℝ) • f := by
        rw [zero_smul]
        exact le_antisymm ((le_add_of_nonneg_right hg.nonneg).trans_eq hz) hf.nonneg
      have hg₀ : g = (0:ℝ) • g := by
        rw [zero_smul]
        exact le_antisymm ((le_add_of_nonneg_left hf.nonneg).trans_eq hz) hg.nonneg
      have z₁ (b : Point 2 → ℝ) : crossValue ν U v f b (axisPoint s) (axisPoint (-s)) = 0 := by
        rw [hf₀,cross_smul,zero_mul]
      have z₂ (b : Point 2 → ℝ) : crossValue ν U v g b (axisPoint s) (axisPoint (-s)) = 0 := by
        rw [hg₀,cross_smul,zero_mul]
      rw [z₁,z₁,z₂,z₂]
      simp
    have key := mirrored_point W (a := fun p => cond p f g) (fun p => by cases p; exacts [hg,hf])
      (fun p => by cases p; exacts [eg,ef]) (by simpa only [Fintype.sum_bool,Bool.cond_true,Bool.cond_false] using hz) hs hs'
        fun p => cond p u w
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Bool.cond_true,Bool.cond_false] at key
    linarith only [key]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
