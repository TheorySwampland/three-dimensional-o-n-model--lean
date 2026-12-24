module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodConstant

/-! Two legs which end at one double are the product of the two legs, at all distinct points. The symmetric windows are concentrated at a point of the mirror plane and at one further point, and rotations and translations give all positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Pair (profile)
open Harmonic.Limit (value)
open scoped Topology Matrix
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α : ℝ}
  {a b φ : Point 2 → ℝ} {p q x : Point 2} {Q : Matrix (Fin 3) (Fin 3) ℝ}

theorem fold_fold (q : Point 2) : fold (fold q) = q := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [fold]
  · simp [fold,Function.update_of_ne hi]

theorem fold_sub (p q : Point 2) : fold (p-q) = fold p-fold q := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [fold]; ring
  · simp [fold,Function.update_of_ne hi]

theorem fold_norm (q : Point 2) : ‖fold q‖ = ‖q‖ := by
  simp only [Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst hi; simp [fold]
  · simp [fold,Function.update_of_ne hi]

theorem fold_continuous : Continuous fold :=
  Continuous.update continuous_id 0 ((continuous_apply (0 : Fin 3)).neg)

/-- The matrix of the reflection of the first coordinate. -/
def folding : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1,1,1]

theorem folding_turn : folding.transpose*folding = 1 := by
  rw [folding,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i; fin_cases i <;> simp

theorem folding_mulVec (q : Point 2) : folding.mulVec q = fold q := by
  funext i
  rw [folding,Matrix.mulVec_diagonal]
  fin_cases i <;> simp [fold]

/-- A window together with its mirror image. -/
def paired (φ : Point 2 → ℝ) (q : Point 2) : ℝ := φ q+φ (fold q)

/-- An orthogonal matrix carries every point into the mirror plane. -/
theorem exists_level (p : Point 2) : ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose*Q = 1 ∧ Q.mulVec p 0 = 0 := by
  let r := Real.sqrt (p ⬝ᵥ p)
  have hn : 0 ≤ p ⬝ᵥ p := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hr : r*r = p ⬝ᵥ p := Real.mul_self_sqrt hn
  let e : Point 2 := Pi.single 1 1
  let u := p-r • e
  by_cases hu : u ⬝ᵥ u = 0
  · refine ⟨1,by simp,?_⟩
    have h : u = 0 := by
      have := Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (u i))|>.mp hu
      funext i
      exact mul_self_eq_zero.mp (this i (Finset.mem_univ i))
    have h₀ := congrFun h 0
    simp only [u,e,Pi.sub_apply,Pi.smul_apply,Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),smul_zero,sub_zero,
      Pi.zero_apply] at h₀
    rw [Matrix.one_mulVec,h₀]
  · refine ⟨flip u,by rw [flip_transpose,flip_square hu],?_⟩
    have he : e ⬝ᵥ e = 1 := by simp [e]
    have hp : p ⬝ᵥ e = p 1 := by simp [e]
    have hp' : e ⬝ᵥ p = p 1 := by simp [e]
    have h₁ : u ⬝ᵥ u = 2*(u ⬝ᵥ p) := by
      simp only [u,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,he,hp,hp',smul_eq_mul,← hr]
      ring
    have h₂ : u ⬝ᵥ p ≠ 0 := fun h => hu (by rw [h₁,h,mul_zero])
    rw [flip_mulVec,h₁]
    have h₃ : 2/(2*(u ⬝ᵥ p))*(u ⬝ᵥ p) = 1 := by field_simp
    rw [h₃,one_smul]
    simp only [u,sub_sub_cancel,e,Pi.smul_apply,Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),smul_zero]

variable (W : World ν η U v)
include W

theorem tripod_shift (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) (h : Point 2) :
    tripod ν U v (p+h) (q+h) (x+h) = tripod ν U v p q x := by
  have := value_move W.joint crossLabel (tripod_injective h₁ h₂ h₃) h
  rw [tripod,tripod,← this]
  congr 1
  funext j; rcases j with j | j; fin_cases j <;> rfl; rfl

theorem tripod_turn (hQ : Q.transpose*Q = 1) (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) :
    tripod ν U v (Q.mulVec p) (Q.mulVec q) (Q.mulVec x) = tripod ν U v p q x := by
  have := value_turn W.joint W.pos W.small crossLabel (tripod_injective h₁ h₂ h₃) hQ
  rw [tripod,tripod,← this]
  congr 1
  funext j; rcases j with j | j; fin_cases j <;> rfl; rfl

/-- The three point reading is continuous in both legs. -/
theorem tripod_continuous (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) :
    ContinuousAt (fun z : Point 2 × Point 2 => tripod ν U v z.1 z.2 x) (p,q) := by
  let X (z : Point 2 × Point 2) : Fin 2 ⊕ Unit → Point 2 := Sum.elim ![z.1,z.2] fun _ => x
  have hX : Continuous X := by
    refine continuous_pi fun j => ?_
    rcases j with j | j
    · fin_cases j
      · exact continuous_fst
      · exact continuous_snd
    · exact continuous_const
  let R := ‖X (p,q)‖+1
  have hs : X (p,q) ∈ spots (Fin 2 ⊕ Unit) R :=
    ⟨fun j => (norm_le_pi_norm (X (p,q)) j).trans_lt (lt_add_one _),tripod_injective h₁ h₂ h₃⟩
  have h := (W.joint.continuous crossLabel (W := spots (Fin 2 ⊕ Unit) R) fun Y hY => hY.2).continuousAt
    ((spots_open _ R).mem_nhds hs)
  exact ContinuousAt.comp (f := X) h hX.continuousAt

omit W in
theorem paired_continuous (h : Continuous φ) : Continuous (paired φ) := h.add (h.comp fold_continuous)

/-- The reading at a point of the mirror plane and at one further point. -/
theorem tripod_plane (hα : ∀ a b, Folded a → Folded b → legsValue ν U v a b 0 = 2*α*
      ((gaze ν U v (fun _ : Unit => a) armLabel fun _ => 0)*(gaze ν U v (fun _ : Unit => b) armLabel fun _ => 0)))
    (hp : p 0 = 0) (h₁ : p ≠ q) (h₂ : p ≠ 0) (h₃ : q ≠ 0) :
    tripod ν U v p q 0 = 2*α*(profile ν (U:Filter ι) v .magnetic p*profile ν (U:Filter ι) v .magnetic q) := by
  let G := profile ν (U:Filter ι) v .magnetic
  let T (z : Point 2 × Point 2) := tripod ν U v z.1 z.2 0-2*α*(G z.1*G z.2)
  have hfp : fold p = p := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [fold,hp]
    · simp [fold,Function.update_of_ne hi]
  have hG : ContinuousOn G {x | x ≠ 0} := Harmonic.Pair.continuous W.joint .magnetic
  have hop : IsOpen {x : Point 2 | x ≠ 0} := isOpen_ne
  have cT : ContinuousAt T (p,q) := by
    refine (tripod_continuous W h₁ h₂ h₃).sub (continuousAt_const.mul (ContinuousAt.mul ?_ ?_))
    · exact ContinuousAt.comp (f := Prod.fst) (hG.continuousAt (hop.mem_nhds h₂)) continuousAt_fst
    · exact ContinuousAt.comp (f := Prod.snd) (hG.continuousAt (hop.mem_nhds h₃)) continuousAt_snd
  by_contra hne
  have hT : T (p,q) ≠ 0 := sub_ne_zero.mpr hne
  let c := |T (p,q)|/2
  have hc : 0 < c := half_pos (abs_pos.mpr hT)
  obtain ⟨ε₀,hε₀,hd⟩ := Metric.continuousAt_iff.mp cT c hc
  let m := min (min ‖p‖ ‖q‖) ‖p-q‖
  have hm : 0 < m := lt_min (lt_min (norm_pos_iff.mpr h₂) (norm_pos_iff.mpr h₃)) (norm_pos_iff.mpr (sub_ne_zero.mpr h₁))
  have m₁ : m ≤ ‖p‖ := (min_le_left ..).trans (min_le_left ..)
  have m₂ : m ≤ ‖q‖ := (min_le_left ..).trans (min_le_right ..)
  have m₃ : m ≤ ‖p-q‖ := min_le_right ..
  let ε := min ε₀ (m/2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hm)
  have ε₁ : ε ≤ ε₀ := min_le_left ..
  have ε₂ : ε ≤ m/2 := min_le_right ..
  obtain ⟨φ,hφ⟩ := exists_peak p hε
  obtain ⟨χ,hχ⟩ := exists_peak q hε
  have sφ (u) (hu : paired φ u ≠ 0) : ‖u-p‖ < ε := by
    by_cases h : φ u = 0
    · have h' : φ (fold u) ≠ 0 := fun h' => hu (by rw [paired,h,h',add_zero])
      have := hφ.near _ h'
      rwa [← hfp,← fold_sub,fold_norm] at this
    · exact hφ.near u h
  have sχ (u) (hu : paired χ u ≠ 0) : ‖u-q‖ < ε ∨ ‖fold u-q‖ < ε := by
    by_cases h : χ u = 0
    · exact .inr (hχ.near _ fun h' => hu (by rw [paired,h,h',add_zero]))
    · exact .inl (hχ.near u h)
  have low {u w : Point 2} (hu : ‖u-w‖ < ε) (hw : m ≤ ‖w‖) : m/2 ≤ ‖u‖ := by
    have := norm_sub_norm_le w u
    rw [norm_sub_rev] at this
    linarith only [this,hu,hw,ε₂]
  have high {u w : Point 2} (hu : ‖u-w‖ < ε) : ‖u‖ ≤ ‖w‖+m := by
    have := norm_sub_norm_le u w
    linarith only [this,hu,ε₂,hm]
  have bφ (u) (hu : paired φ u ≠ 0) : m/2 ≤ ‖u‖ ∧ ‖u‖ ≤ ‖p‖+‖q‖+m :=
    ⟨low (sφ u hu) m₁,(high (sφ u hu)).trans (by linarith only [norm_nonneg q])⟩
  have bχ (u) (hu : paired χ u ≠ 0) : m/2 ≤ ‖u‖ ∧ ‖u‖ ≤ ‖p‖+‖q‖+m := by
    rcases sχ u hu with h | h
    · exact ⟨low h m₂,(high h).trans (by linarith only [norm_nonneg p])⟩
    · rw [← fold_norm]
      exact ⟨low h m₂,(high h).trans (by linarith only [norm_nonneg p])⟩
  have fold_paired (ψ : Point 2 → ℝ) (u : Point 2) : paired ψ (fold u) = paired ψ u := by
    rw [paired,paired,fold_fold,add_comm]
  have pos {ψ : Point 2 → ℝ} (h : 0 ≤ ψ) : 0 ≤ paired ψ := fun u => add_nonneg (h u) (h _)
  have fold_window {ψ : Point 2 → ℝ} {y : Point 2} (h : Peak y ε ψ) (hb : ∀ u, paired ψ u ≠ 0 → m/2 ≤ ‖u‖ ∧ ‖u‖ ≤ ‖p‖+‖q‖+m) :
      Folded (paired ψ) := by
    refine ⟨m/128,‖p‖+‖q‖+m,by positivity,by linarith only [norm_nonneg p,norm_nonneg q,hm],
      ⟨paired_continuous h.continuous,pos h.nonneg,fun u hu => ⟨by linarith only [(hb u hu).1],(hb u hu).2⟩,
        fold_paired ψ,fun h₀ => h.nonzero ?_⟩⟩
    funext u
    have h₁ : ψ u+ψ (fold u) = 0 := congrFun h₀ u
    have h₂ : 0 ≤ ψ u := h.nonneg u
    have h₃ : 0 ≤ ψ (fold u) := h.nonneg _
    exact le_antisymm (by rw [Pi.zero_apply]; linarith only [h₁,h₃]) h₂
  have Fφ := fold_window hφ bφ
  have Fχ := fold_window hχ bχ
  have key := hα _ _ Fφ Fχ
  have leg_of {ψ : Point 2 → ℝ} (h : Folded ψ) (hb : ∀ u, ψ u ≠ 0 → m/2 ≤ ‖u‖ ∧ ‖u‖ ≤ ‖p‖+‖q‖+m) : Leg (m/2) ψ := by
    obtain ⟨t,L,_,_,h⟩ := h
    exact ⟨h.continuous,h.nonneg,h.leg.compact,fun u hu => (hb u hu).1⟩
  have Lφ := leg_of Fφ bφ
  have Lχ := leg_of Fχ bχ
  have h₀ : ‖(0:Point 2)‖ < m/2 := by rw [norm_zero]; exact half_pos hm
  obtain ⟨i₁,e₁⟩ := legs_product W Lφ Lχ h₀
  obtain ⟨i₂,e₂⟩ := leg_profile W Lφ h₀
  obtain ⟨i₃,e₃⟩ := leg_profile W Lχ h₀
  simp only [sub_zero] at i₂ i₃ e₂ e₃
  rw [e₁,e₂,e₃,← integral_prod_mul,← integral_const_mul,← sub_eq_zero,← integral_sub i₁
    ((i₂.mul_prod i₃).const_mul _)] at key
  -- the difference has a fixed sign on the support
  have near (z : Point 2 × Point 2) (h : paired φ z.1*paired χ z.2 ≠ 0) : |T z-T (p,q)| < c := by
    have hz₁ := left_ne_zero_of_mul h
    have hz₂ := right_ne_zero_of_mul h
    rcases sχ z.2 hz₂ with h' | h'
    · have : dist z (p,q) < ε₀ := by
        rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
        exact (max_lt (sφ z.1 hz₁) h').trans_le ε₁
      exact hd this
    · have k₁ : ‖fold z.1-p‖ < ε := by rw [← hfp,← fold_sub,fold_norm]; exact sφ z.1 hz₁
      have : dist (fold z.1,fold z.2) (p,q) < ε₀ := by
        rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
        exact (max_lt k₁ h').trans_le ε₁
      have e : T (fold z.1,fold z.2) = T z := by
        have n₁ : z.1 ≠ 0 := norm_pos_iff.mp ((half_pos hm).trans_le (bφ _ hz₁).1)
        have n₂ : z.2 ≠ 0 := norm_pos_iff.mp ((half_pos hm).trans_le (bχ _ hz₂).1)
        have n₃ : z.1 ≠ z.2 := fun hh => by
          rw [← hh] at h'
          have := norm_sub_le_norm_sub_add_norm_sub p (fold z.1) q
          rw [norm_sub_rev p (fold z.1)] at this
          linarith only [this,h',k₁,m₃,ε₂]
        have t₁ := tripod_turn W folding_turn n₃ n₁ n₂
        rw [Matrix.mulVec_zero,folding_mulVec,folding_mulVec] at t₁
        have t₂ (y : Point 2) : G (fold y) = G y := by
          rw [← folding_mulVec]; exact profile_turn W .magnetic folding_turn y
        simp only [T,t₁,t₂]
      rw [← e]
      exact hd this
  have pp : 0 ≤ᵐ[volume.prod volume] fun z : Point 2 × Point 2 => paired φ z.1*paired χ z.2 :=
    .of_forall fun z => mul_nonneg (pos hφ.nonneg _) (pos hχ.nonneg _)
  have int {ψ : Point 2 → ℝ} (h : Leg (m/2) ψ) : Integrable ψ := h.continuous.integrable_of_hasCompactSupport h.compact
  have one {ψ : Point 2 → ℝ} {y : Point 2} (h : Peak y ε ψ) (hi : Integrable (paired ψ)) : 1 ≤ ∫ u, paired ψ u := by
    rw [← h.mass]
    exact integral_mono h.integrable hi fun u => le_add_of_nonneg_right (h.nonneg _)
  have ip := (int Lφ).mul_prod (int Lχ)
  have mass : 1 ≤ ∫ z : Point 2 × Point 2, paired φ z.1*paired χ z.2 ∂volume.prod volume := by
    rw [integral_prod_mul]
    have k₁ := one hφ (int Lφ)
    have k₂ := one hχ (int Lχ)
    nlinarith only [k₁,k₂]
  have iT : Integrable (fun z : Point 2 × Point 2 => paired φ z.1*paired χ z.2*T z) (volume.prod volume) := by
    refine (i₁.sub ((i₂.mul_prod i₃).const_mul (2*α))).congr (.of_forall fun z => ?_)
    simp only [T,Pi.sub_apply]
    ring
  have key' : ∫ z : Point 2 × Point 2, paired φ z.1*paired χ z.2*T z ∂volume.prod volume = 0 := by
    rw [← key]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [T]
    ring
  have bound := integral_mono_ae (iT.sub (ip.mul_const (T (p,q)))).norm (ip.mul_const c) (.of_forall fun z => by
    simp only [Pi.sub_apply]
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (pos hφ.nonneg _) (pos hχ.nonneg _))]
    by_cases hz : paired φ z.1*paired χ z.2 = 0
    · rw [hz,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (near z hz).le (mul_nonneg (pos hφ.nonneg _) (pos hχ.nonneg _)))
  have b₁ := (norm_integral_le_integral_norm (μ := volume.prod volume)
    ((fun z : Point 2 × Point 2 => paired φ z.1*paired χ z.2*T z)-fun z => paired φ z.1*paired χ z.2*T (p,q))).trans bound
  rw [integral_sub' iT (ip.mul_const _),key',zero_sub,norm_neg,integral_mul_const,integral_mul_const,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (zero_le_one.trans mass)] at b₁
  have b₂ := le_of_mul_le_mul_left b₁ (zero_lt_one.trans_le mass)
  have b₃ := abs_pos.mpr hT
  simp only [c] at b₂
  linarith only [b₂,b₃]

/-- Two legs which end at one double, at all distinct points. -/
theorem tripod_formula (hα : ∀ a b, Folded a → Folded b → legsValue ν U v a b 0 = 2*α*
      ((gaze ν U v (fun _ : Unit => a) armLabel fun _ => 0)*(gaze ν U v (fun _ : Unit => b) armLabel fun _ => 0)))
    (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) : tripod ν U v p q x =
      2*α*(profile ν (U:Filter ι) v .magnetic (p-x)*profile ν (U:Filter ι) v .magnetic (q-x)) := by
  have n₁ : p-x ≠ q-x := fun h => h₁ (sub_left_injective h)
  have n₂ : p-x ≠ 0 := sub_ne_zero.mpr h₂
  have n₃ : q-x ≠ 0 := sub_ne_zero.mpr h₃
  have e := tripod_shift W n₁ n₂ n₃ x
  rw [sub_add_cancel,sub_add_cancel,zero_add] at e
  obtain ⟨Q,hQ,h₀⟩ := exists_level (p-x)
  have hi := turn_injective hQ
  have z : Q.mulVec 0 = 0 := Matrix.mulVec_zero Q
  have m₂ : Q.mulVec (p-x) ≠ 0 := fun h => n₂ (hi (h.trans z.symm))
  have m₃ : Q.mulVec (q-x) ≠ 0 := fun h => n₃ (hi (h.trans z.symm))
  have t := tripod_turn W hQ n₁ n₂ n₃
  rw [z] at t
  rw [e,← t,tripod_plane W hα h₀ (hi.ne n₁) m₂ m₃,profile_turn W .magnetic hQ,profile_turn W .magnetic hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
