module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.MirroredSum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Result

/-! Positivity of a mirrored pair of marks in the scaling limit. The windows of the free boxes are symmetric in the coordinate plane, and the boxes are chosen after the windows. -/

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
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
variable {a : Bool → Point 2 → ℝ} {f g : Point 2 → ℝ}

theorem folded_twice (q : Point 2) : fold (fold q) = q := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [fold]
  · simp [fold,Function.update_of_ne hi]

theorem continuous_folded : Continuous fold :=
  continuous_id.update 0 ((continuous_apply 0).neg)

theorem norm_folded (q : Point 2) : ‖fold q‖ = ‖q‖ := by
  have h (q : Point 2) : ‖fold q‖ ≤ ‖q‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr fun i => by
    by_cases hi : i = 0
    · subst hi
      rw [show fold q 0 = -q 0 by simp [fold],norm_neg]
      exact norm_le_pi_norm q 0
    · rw [show fold q i = q i by simp [fold,Function.update_of_ne hi]]
      exact norm_le_pi_norm q i
  refine le_antisymm (h q) ?_
  have := h (fold q)
  rwa [folded_twice] at this

theorem point_fold (n : ℕ) (x : Site) : point n ((Normal.axis 0).mirror 0 x) = fold (point n x) := by
  rw [Normal.axis_mirror]
  funext i
  change Harmonic.Spatial.unit n*((axisReflection 0 0 x i : ℤ):ℝ) = Function.update (point n x) 0 (-(Harmonic.Spatial.unit n*(x 0:ℝ))) i
  by_cases hi : i = 0
  · subst hi; simp [axisReflection]
  · rw [axisReflection,Function.update_of_ne hi,Function.update_of_ne hi]; rfl

theorem box_fold {m : ℕ} {x : Site} (hx : x ∈ box m) : (Normal.axis 0).mirror 0 x ∈ box m := by
  rw [Normal.axis_mirror]
  refine Fintype.mem_piFinset.mpr fun i => ?_
  have h (i) := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  rw [Finset.mem_Icc,axisReflection]
  by_cases hi : i = 0
  · subst hi
    rw [Function.update_self]
    have := h 0
    constructor <;> omega
  · rw [Function.update_of_ne hi]; exact h i

section Panel
variable {J : Type} [Fintype J] {A : Point 2 → ℝ} {θ : J → Point 2 → ℝ} {M M' : ℝ} {L n : ℕ} {Λ : Finset Site}

/-- The window experiment of a box which contains the origin. -/
def panel (hν : IsFreeBoundaryState betaChi ν) (hA : Bump A M L) (hθ : ∀ j, Bump (θ j) M' L) (h : 0 < legBox Λ ν n A A)
    (h₀ : (0:Site) ∈ Λ) : Panel.Trial J where
  box := Λ
  inside := h₀
  w := base Λ ν n A
  W := fun j => inside Λ (mark ν n (θ j))
  V := inside Λ (mark ν n (∑ j, θ j))
  ordinary := base_nonneg hν hA
  double := fun j x => mark_nonneg hν (hθ j) x.val
  positive := fun x => mark_nonneg hν (Bump.sum Finset.univ fun j _ => hθ j) x.val
  envelope := (experiment hν hA hθ h).envelope
  unit := base_unit h

theorem panel_trial (hν : IsFreeBoundaryState betaChi ν) (hA : Bump A M L) (hθ : ∀ j, Bump (θ j) M' L)
    (h : 0 < legBox Λ ν n A A) (h₀ : (0:Site) ∈ Λ) : trial hν hA hθ Λ n = Signed.ofBox (panel hν hA hθ h h₀) := by
  rw [trial_eq hν hA hθ h]; rfl
end Panel

theorem leg_total (Λ : Finset Site) (n : ℕ) (a : Bool → Point 2 → ℝ) :
    inside Λ (leg ν n (∑ p, a p)) = ∑ p, inside Λ (leg ν n (a p)) := funext fun x => by
  change (∑ p, a p) (point n x.val)/legUnit ν n = _
  rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_div]
  rfl

theorem variance_parts (Λ : Finset Site) (n : ℕ) (d : Bool → ℝ) (a : Bool → Point 2 → ℝ) :
    variance (freeGraph betaChi_pos.le Λ) (∑ p, d p • inside Λ (leg ν n (a p))) 1 =
      ∑ k : Bool × Bool, d k.1*d k.2*legBox Λ ν n (a k.1) (a k.2) := by
  have e : (∑ p, d p • inside Λ (leg ν n (a p))) = fun i => ∑ p, d p*inside Λ (leg ν n (a p)) i := funext fun i => by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e]
  simp only [variance,spread]
  exact comb_pair d (fun p => inside Λ (leg ν n (a p))) _

variable (W : World ν η U v)
include W

/-- The pair of mirrored marks, averaged over a window, is a positive form in symmetric leg windows. -/
theorem mirrored_average (hπ : Spread r π) (h₀ : π ≠ 0) (hs : Far δ π fun q => π (fold q)) (hup : ∀ q, π q ≠ 0 → 0 ≤ q 0)
    (ha : ∀ p, Leg t (a p)) (he : ∀ p q, a p (fold q) = a p q) (hz : ∑ p, a p ≠ 0) (hr : r < t) (hδ : 0 < δ) (d : Bool → ℝ) :
    0 ≤ ∑ k : Bool × Bool, d k.1*d k.2*∫ X, π X*∫ y, π (fold y)*crossValue ν U v (a k.1) (a k.2) X y := by
  have hν := W.joint.free
  have hv := W.joint.grows
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  let φ : Point 2 → ℝ := fun q => π (fold q)
  have hφ : Spread r φ := ⟨hπ.continuous.comp continuous_folded,fun q => hπ.nonneg (fold q),fun q hq => by
    rw [← norm_folded]; exact hπ.inside _ hq⟩
  obtain ⟨M,L,hB⟩ := common_bump (p := ![π,φ,a true,a false]) fun j => by
    fin_cases j; exacts [hπ.bump,hφ.bump,(ha true).bump,(ha false).bump]
  have hθ (j : Bool) : Bump (cond j π φ) M L := by cases j; exacts [hB 1,hB 0]
  have hB' (p : Bool) : Bump (a p) M L := by cases p; exacts [hB 3,hB 2]
  let A : Point 2 → ℝ := ∑ p, a p
  have hAc : Continuous A := by
    rw [show A = fun X => ∑ p, a p X from funext fun X => Finset.sum_apply ..]
    exact continuous_finsetSum _ fun p _ => (ha p).continuous
  have hAB : Bump A (∑ _p : Bool, M) L := Bump.sum Finset.univ fun p _ => hB' p
  have hap : Apart (fun j : Bool => cond j π φ) δ := fun j j' hj X Y hX hY => by
    cases j <;> cases j'
    · exact absurd rfl hj
    · rw [dist_comm]; exact hs Y X hY hX
    · exact hs X Y hX hY
    · exact absurd rfl hj
  -- the boxes
  obtain ⟨Λ₁,h₁⟩ := supply_on W.joint hscope hindex W.pos W.small hAc hz hAB hθ hδ hap
  choose Λ₂ h₂ using fun k : Bool × Bool => (word_limits W hπ h₀ hφ hs (ha k.1) (ha k.2) hr hδ).2
  obtain ⟨Λ₃,h₃⟩ := (circle_limits W hπ h₀ hφ hs (ha true) hr hδ).2
  choose Λ₄ h₄ using fun k : Bool × Bool => pairing_boxes W.joint W.pos.le (ha k.1).continuous (ha k.2).continuous (hB' k.1) (hB' k.2)
  let Q := pairing ν (U:Filter ι) v A A
  let D : ι → Finset Site := fun i => box (L*2^(v i))
  let C := (Real.sqrt Q)⁻¹+1
  let w : ι → ℝ := fun i => ∑ x ∈ D i, ((∑ p, |C*leg ν (v i) (a p) x|)+|mark ν (v i) π x|)
  choose Λ₅ h₅ using fun i => eventually_atTop.mp (Mirror.near_eventually (D i) (Real.exp_pos (-((v i:ℝ)*(1+w i)))))
  let Λ : ι → Finset Site := fun i => Λ₁ i ∪ (Λ₃ i ∪ (D i ∪ (Λ₅ i ∪ Finset.univ.biUnion fun k => Λ₂ k i ∪ Λ₄ k i)))
  have mem (i : ι) (x : Site) : x ∈ Λ i ↔ x ∈ Λ₁ i ∨ x ∈ Λ₃ i ∨ x ∈ D i ∨ x ∈ Λ₅ i ∨ ∃ k, x ∈ Λ₂ k i ∨ x ∈ Λ₄ k i := by
    simp only [Λ,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and]
  obtain ⟨s₁,hpos,hlim⟩ := h₁ Λ (.of_forall fun i x hx => (mem i x).mpr (.inl hx))
  have l₂ (k) := h₂ k Λ (.of_forall fun i x hx => (mem i x).mpr (.inr (.inr (.inr (.inr ⟨k,.inl hx⟩)))))
  have l₃ := h₃ Λ (.of_forall fun i x hx => (mem i x).mpr (.inr (.inl hx)))
  have l₄ (k) := h₄ k Λ (.of_forall fun i x hx => (mem i x).mpr (.inr (.inr (.inr (.inr ⟨k,.inr hx⟩)))))
  have hD (i : ι) : D i ⊆ Λ i := fun x hx => (mem i x).mpr (.inr (.inr (.inl hx)))
  have l₅ (i : ι) : Mirror.Near (D i) (Λ i) (Real.exp (-((v i:ℝ)*(1+w i)))) :=
    h₅ i (Λ i) fun x hx => (mem i x).mpr (.inr (.inr (.inr (.inl hx))))
  have hzero (i : ι) : (0:Site) ∈ Λ i := hD i (Fintype.mem_piFinset.mpr fun j => by
    rw [Finset.mem_Icc]
    change -((L*2^(v i):ℕ):ℤ) ≤ 0 ∧ (0:ℤ) ≤ _
    constructor <;> omega)
  have hQ : 0 < Q := pairing_pos W.joint W.pos.le hAc hAB.nonneg (Nat.cast_nonneg L) hAB.support hz
  -- all indices with a nondegenerate experiment
  let S : Set ι := {i | 0 < legBox (Λ i) ν (v i) A A}
  obtain ⟨g,hg⟩ := restrict_filter (U := U) (S := S) hpos
  have hm : Tendsto ((↑) : S → ι) g U := by rw [← hg]; exact tendsto_map
  let B : S → Panel.Trial Bool := fun i => panel hν hAB hθ i.2 (hzero i)
  have hseq : Signed.Sequence (fun i => Signed.ofBox (B i)) g := by
    have := Sequence.along s₁ hm
    rwa [show (fun i : S => trial W.joint.free hAB hθ (Λ i) (v i)) = fun i => Signed.ofBox (B i) from
      funext fun i => panel_trial hν hAB hθ i.2 (hzero i)] at this
  let c : ι → ℝ := fun i => (Real.sqrt (legBox (Λ i) ν (v i) A A))⁻¹
  have hc₀ (i : ι) : 0 ≤ c i := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc : Tendsto c U (𝓝 (Real.sqrt Q)⁻¹) := ((Real.continuous_sqrt.tendsto _).comp hlim).inv₀ (Real.sqrt_pos.mpr hQ).ne'
  have hc₂ : Tendsto (fun i => c i^(2*1)) U (𝓝 Q⁻¹) := by
    have := hc.pow (2*1)
    rwa [mul_one,inv_pow,Real.sq_sqrt hQ.le] at this
  let s : ∀ i : S, Mirror.Windows (Signed.ofBox (B i)) Bool := fun i =>
    { u := fun p => c i • inside (Λ i) (leg ν (v i) (a p))
      nonneg := fun p x => mul_nonneg (hc₀ i) (leg_nonneg hν (hB' p) x.val)
      sum := by
        change ∑ p, c i • inside (Λ i) (leg ν (v i) (a p)) = c i • inside (Λ i) (leg ν (v i) (∑ p, a p))
        rw [leg_total,Finset.smul_sum] }
  have blend (i : S) (e : Bool → ℝ) : (s i).blend e = c i • ∑ p, e p • inside (Λ i) (leg ν (v i) (a p)) := by
    change ∑ p, e p • c i • inside (Λ i) (leg ν (v i) (a p)) = _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_comm ..
  -- the limits of the forms
  have lim (T : Finset Bool) (p q : Bool) : ∃ l, Tendsto (fun i => (s i).form T p q) g (𝓝 l) := by
    obtain ⟨K,hK⟩ := hseq.time T.card
    exact Bridge.Separation.bounded_limit g (hK.mono fun i hi => ⟨((s i).form_bound T p q).1,
      ((s i).form_bound T p q).2.trans (((Signed.ofBox (B i)).moment_bound 1 T).2.trans hi)⟩)
  choose T hT using lim
  let ρ := ∫ X, π X*∫ y, φ y*ringValue ν U v (y-X)
  have hu : ({true,false} : Finset Bool) = Finset.univ := rfl
  have hreads : Mirror.Reads g s true false (ρ/2) (T ∅) (T {true}) (T {false}) (T {true,false}) :=
    ⟨((l₃.comp hm).div_const 2).congr fun i => by
      rw [hu]; exact (ring_parts (Λ i) (v i) π φ).symm,hT _,hT _,hT _,hT _⟩
  have hplain (e : Bool → ℝ) (h : 0 ≤ e) : Mirror.quad (T ∅) e = Q⁻¹*∑ k : Bool × Bool, e k.1*e k.2*pairing ν (U:Filter ι) v (a k.1) (a k.2) := by
    refine tendsto_nhds_unique (Mirror.quad_limit hreads.plain e) ?_
    refine (((hc₂.mul (tendsto_finsetSum Finset.univ fun k _ => (l₄ k).const_mul (e k.1*e k.2))).comp hm).congr fun i => ?_)
    rw [← (s i).variance_blend h,blend,Function.comp_apply,mul_one]
    refine Eq.trans (congrArg _ (variance_parts (Λ i) (v i) e a).symm) ?_
    exact (variance_smul ..).symm
  have plain : Mirror.quad (T ∅) d = Q⁻¹*∑ k : Bool × Bool, d k.1*d k.2*pairing ν (U:Filter ι) v (a k.1) (a k.2) := by
    have e₁ := hplain (fun p => cond p 1 0) fun p => by cases p <;> simp
    have e₂ := hplain (fun p => cond p 0 1) fun p => by cases p <;> simp
    have e₃ := hplain (fun _ => 1) fun p => zero_le_one
    simp only [Mirror.quad,Fintype.sum_prod_type,Fintype.sum_bool,Bool.cond_true,Bool.cond_false,mul_one,one_mul,
      mul_zero,zero_mul,add_zero,zero_add] at e₁ e₂ e₃ ⊢
    linear_combination d true^2*e₁+d false^2*e₂+d true*d false*(e₃-e₁-e₂)
  have both := tendsto_nhds_unique (Mirror.signed_both hseq hreads d 1 (by decide)) (((hc₂.mul ((tendsto_finsetSum Finset.univ
    fun k _ => (l₂ k).const_mul (d k.1*d k.2)).div_const 2)).comp hm).congr fun i => by
      have : Nonempty ↥(Λ i) := ⟨⟨0,hzero i⟩⟩
      rw [blend]
      exact (congrArg (c i^(2*1)*·) (mixed_parts (Λ i) (v i) π φ d a).symm).trans (Mirror.mixed_smul ..).symm)
  -- the windows are symmetric
  have hmir (i : S) : Mirror.Mirrored (B i) (s i) true false (Normal.axis 0) 0 (D i) (fun p x => c i*leg ν (v i) (a p) x)
      (mark ν (v i) π) (Equiv.refl _) := by
    refine ⟨hD i,fun x hx => box_fold hx,fun p x hx => ?_,fun x hx => ⟨?_,?_⟩,fun p x => rfl,fun x => rfl,fun x => ?_,fun p x => ?_⟩
    · exact (hB' p).lattice (div_ne_zero_iff.mp (right_ne_zero_of_mul hx)).1
    · exact (hB 0).lattice (div_ne_zero_iff.mp hx).1
    · have h := hup _ (div_ne_zero_iff.mp hx).1
      have h' : 0 ≤ Harmonic.Spatial.unit (v i)*(x 0:ℝ) := h
      have hp : 0 < Harmonic.Spatial.unit (v i) := inv_pos.mpr (by positivity)
      have : (0:ℤ) ≤ x 0 := by exact_mod_cast nonneg_of_mul_nonneg_right h' hp
      rw [Normal.axis_ht]; omega
    · change π (fold (point (v i) x.val))/_ = π (point (v i) _)/_
      rw [point_fold]
    · change c i*(a p (point (v i) x)/_) = c i*(a p (point (v i) _)/_)
      rw [point_fold,he]
  have hnear (K : ℝ) : ∀ᶠ i : S in (g : Filter S), Mirror.Near (D i) (B i).box (Real.exp (-(K*(1+Mirror.size (D i)
      (fun p x => c i*leg ν (v i) (a p) x) (mark ν (v i) π))))) := by
    have k₁ := hm.eventually (hc.eventually (gt_mem_nhds (lt_add_one _)))
    have k₂ := (tendsto_natCast_atTop_atTop.comp hv).comp hm |>.eventually_ge_atTop |K|
    filter_upwards [k₁,k₂] with i g₁ g₂ G hG hb
    refine (l₅ i G hG hb).trans_le (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have g₃ : Mirror.size (D i) (fun p x => c i*leg ν (v i) (a p) x) (mark ν (v i) π) ≤ w i := by
      refine Finset.sum_le_sum fun x _ => add_le_add_left (Finset.sum_le_sum fun p _ => ?_) _
      rw [abs_mul,abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (hc₀ i)]
      exact (le_of_lt g₁).trans (le_abs_self _)
    have g₄ : 0 ≤ Mirror.size (D i) (fun p x => c i*leg ν (v i) (a p) x) (mark ν (v i) π) :=
      Finset.sum_nonneg fun x _ => by positivity
    have g₅ : |K| ≤ (v i:ℝ) := g₂
    calc _ ≤ |K| *(1+Mirror.size (D i) (fun p x => c i*leg ν (v i) (a p) x) (mark ν (v i) π)) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith only [g₄])
      _ ≤ _ := mul_le_mul g₅ (by linarith only [g₃]) (by linarith only [g₄]) (Nat.cast_nonneg _)
  have key := Mirror.free_positive hseq hreads (by decide) hmir hnear (t := d) fun p => rfl
  change 0 ≤ Mirror.quad (T {true,false}) d at key
  have hd : Mirror.double (ρ/2) 1 (Mirror.quad (T ∅) d) (Mirror.quad (T {true}) d) (Mirror.quad (T {false}) d)
      (Mirror.quad (T {true,false}) d) = ρ/2*Mirror.quad (T ∅) d+Mirror.quad (T {true,false}) d := by
    simp [Mirror.double]
  rw [hd,plain] at both
  have e (k : Bool × Bool) := crossed_integral W hπ h₀ hφ hs (ha k.1) (ha k.2) hr hδ
  have total : ∑ k : Bool × Bool, d k.1*d k.2*(∫ X, π X*∫ y, π (fold y)*crossValue ν U v (a k.1) (a k.2) X y) =
      2*Q*Mirror.quad (T {true,false}) d := by
    have e' : ∑ k : Bool × Bool, d k.1*d k.2*(∫ X, π X*∫ y, π (fold y)*crossValue ν U v (a k.1) (a k.2) X y) =
        (∑ k : Bool × Bool, d k.1*d k.2*∫ X, π X*∫ y, φ y*gaze ν U v ![a k.1,a k.2] crossLabels ![X,y]) -
          ρ*∑ k : Bool × Bool, d k.1*d k.2*pairing ν (U:Filter ι) v (a k.1) (a k.2) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (∫ X, π X*∫ y, π (fold y)*crossValue ν U v (a k.1) (a k.2) X y) = _ from e k]
      ring
    rw [e']
    have h := congrArg (2*Q*·) both
    simp only [mul_add] at h
    have hQ' := hQ.ne'
    field_simp at h
    linarith only [h]
  rw [total]
  exact mul_nonneg (mul_nonneg zero_le_two hQ.le) key

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
