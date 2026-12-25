module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Definition

/-! Positivity and the bound (1) of summable/average.md for a positive form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open InnerProductSpace
open scoped ContDiff Laplacian

variable {S : Form} {f g h k H : Space → ℝ}

theorem Window.of_le {K C : ℝ} (hc : ∀ x, |f x| ≤ C) (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ K) : Window f :=
  ⟨K,C,fun x => ⟨hc x,fun hx => by_contra fun h => absurd (hs x h) (not_le.mpr hx)⟩⟩

theorem Window.add (hf : Window f) (hg : Window g) : Window (f + g) := by
  obtain ⟨K,C,hf⟩ := hf
  obtain ⟨L,D,hg⟩ := hg
  refine ⟨max K L,C+D,fun x => ⟨(abs_add_le _ _).trans (add_le_add (hf x).1 (hg x).1),fun hx => ?_⟩⟩
  rw [Pi.add_apply,(hf x).2 ((le_max_left _ _).trans_lt hx),
    (hg x).2 ((le_max_right _ _).trans_lt hx),add_zero]

theorem Window.smul (c : ℝ) (hf : Window f) : Window (c • f) := by
  obtain ⟨K,C,hf⟩ := hf
  refine ⟨K,abs c * C,fun x => ⟨?_,fun hx => ?_⟩⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf x).1 (abs_nonneg c)
  · rw [Pi.smul_apply,(hf x).2 hx,smul_zero]

theorem Window.sub (hf : Window f) (hg : Window g) : Window (f - g) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using hf.add (hg.smul (-1))

theorem Window.dominated (hf : Window f) (hg : ∀ x, |g x| ≤ |f x|) : Window g := by
  obtain ⟨K,C,hf⟩ := hf
  exact ⟨K,C,fun x => ⟨(hg x).trans (hf x).1,fun hx => abs_eq_zero.mp
    (le_antisymm ((hg x).trans_eq (by rw [(hf x).2 hx,abs_zero])) (abs_nonneg _))⟩⟩

theorem Window.abs (hf : Window f) : Window fun x => |f x| :=
  hf.dominated fun _ => (abs_abs _).le

theorem Smooth.window (hf : Smooth f) : Window f := by
  obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  obtain ⟨K,hK⟩ := hf.compact.isCompact.isBounded.exists_norm_le
  exact .of_le (fun x => by simpa using hC x) fun x hx => hK x (subset_tsupport f hx)

theorem laplacian_support {x : Space} (hx : x ∉ tsupport f) : (Δ f) x = 0 := by
  have he : f =ᶠ[nhds x] (0 : Space → ℝ) := by
    simpa using notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(laplacian_congr_nhds he).eq_of_nhds,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [Pi.zero_def]

theorem Smooth.laplacian (hf : Smooth f) : Smooth (Δ f) := by
  refine ⟨?_,hf.compact.mono' fun x hx => by_contra fun h => hx (laplacian_support h)⟩
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine ContDiff.sum fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space) ℝ _).contDiff.comp
    (hf.smooth.iteratedFDeriv_right (m := ∞) (by simp))

/-- The form in the first pair is a semi-inner product. -/
theorem Positive.cauchy (hS : Positive S) (hf : Window f) (hg : Window g)
    (hh : Window h) (hk : Window k) (ph : ∀ x, 0 ≤ h x) (pk : ∀ x, 0 ≤ k x) :
    |S f g h k| ≤ Real.sqrt (S f f h k) * Real.sqrt (S g g h k) := by
  have hq (t : ℝ) : 0 ≤ S g g h k * (t*t) + 2 * S f g h k * t + S f f h k := by
    have := hS.nonneg (f + t • g) h k (hf.add (hg.smul t)) hh hk ph pk
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      hS.swap g f h k] at this
    linarith
  have hd := discrim_le_zero hq
  rw [← Real.sqrt_mul (hS.nonneg f h k hf hh hk ph pk),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by unfold discrim at hd; linarith)

/-- Monotonicity in the nonnegative pair. -/
theorem Positive.mono (hS : Positive S) {h' k' : Space → ℝ} (hf : Window f)
    (hh : Window h) (hk : Window k) (hh' : Window h') (hk' : Window k')
    (ph : ∀ x, 0 ≤ h x) (pk : ∀ x, 0 ≤ k x) (lh : ∀ x, h x ≤ h' x) (lk : ∀ x, k x ≤ k' x) :
    S f f h k ≤ S f f h' k' := by
  have h1 := hS.nonneg f (h' - h) k' hf (hh'.sub hh) hk' (fun x => sub_nonneg.mpr (lh x))
    fun x => (pk x).trans (lk x)
  have h2 := hS.nonneg f h (k' - k) hf hh (hk'.sub hk) ph fun x => sub_nonneg.mpr (lk x)
  simp only [map_sub,LinearMap.sub_apply] at h1 h2
  linarith

/-- The weighted inequality for signed windows. -/
theorem Positive.young (hS : Positive S) {t : ℝ} (ht : 0 < t) (hf : Window f)
    (hg : Window g) (hh : Window h) (hk : Window k) :
    2 * |S f g h k| ≤ t * S f f (fun x => |h x|) (fun x => |k x|) +
      t⁻¹ * S g g (fun x => |h x|) (fun x => |k x|) := by
  have hn {a b : Space → ℝ} (ha : Window a) (hb : Window b) (pa : ∀ x, 0 ≤ a x)
      (pb : ∀ x, 0 ≤ b x) : 2 * |S f g a b| ≤ t * S f f a b + t⁻¹ * S g g a b := by
    have hc := hS.cauchy hf hg ha hb pa pb
    have h1 := hS.nonneg f a b hf ha hb pa pb
    have h2 := hS.nonneg g a b hg ha hb pa pb
    have h3 := two_mul_le_add_sq (Real.sqrt (t * S f f a b)) (Real.sqrt (t⁻¹ * S g g a b))
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_assoc,
      ← Real.sqrt_mul (by positivity),show t * S f f a b * (t⁻¹ * S g g a b) =
        S f f a b * S g g a b by field_simp,Real.sqrt_mul h1] at h3
    linarith
  let p (u : Space → ℝ) : Space → ℝ := fun x => max (u x) 0
  let m (u : Space → ℝ) : Space → ℝ := fun x => max (-u x) 0
  have hp (u : Space → ℝ) (hu : Window u) : Window (p u) := hu.dominated fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hm (u : Space → ℝ) (hu : Window u) : Window (m u) := hu.dominated fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have e1 (u : Space → ℝ) : u = p u - m u := funext fun x => by
    simp only [p,m,Pi.sub_apply]
    rcases le_total 0 (u x) with hx | hx
    · rw [max_eq_left hx,max_eq_right (by linarith),sub_zero]
    · rw [max_eq_right hx,max_eq_left (by linarith)]; ring
  have e2 (u : Space → ℝ) : (fun x => |u x|) = p u + m u := funext fun x => by
    simp only [p,m,Pi.add_apply]
    rcases le_total 0 (u x) with hx | hx
    · rw [max_eq_left hx,max_eq_right (by linarith),add_zero,abs_of_nonneg hx]
    · rw [max_eq_right hx,max_eq_left (by linarith),zero_add,abs_of_nonpos hx]
  have pp (u : Space → ℝ) (x : Space) : 0 ≤ p u x := le_max_right _ _
  have pm (u : Space → ℝ) (x : Space) : 0 ≤ m u x := le_max_right _ _
  have h1 := hn (hp h hh) (hp k hk) (pp h) (pp k)
  have h2 := hn (hp h hh) (hm k hk) (pp h) (pm k)
  have h3 := hn (hm h hh) (hp k hk) (pm h) (pp k)
  have h4 := hn (hm h hh) (hm k hk) (pm h) (pm k)
  have hs : |S f g h k| ≤ |S f g (p h) (p k)| + |S f g (p h) (m k)| +
      (|S f g (m h) (p k)| + |S f g (m h) (m k)|) := by
    conv_lhs => rw [e1 h,e1 k]
    simp only [map_sub,LinearMap.sub_apply]
    rw [show S f g (p h) (p k) - S f g (m h) (p k) - (S f g (p h) (m k) - S f g (m h) (m k)) =
      (S f g (p h) (p k) - S f g (p h) (m k)) - (S f g (m h) (p k) - S f g (m h) (m k)) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
  rw [e2 h,e2 k]
  simp only [map_add,LinearMap.add_apply]
  linarith

/-- The four window bound, summable/average.md (1). -/
theorem Positive.abs_le (hS : Positive S) (hf : Window f) (hg : Window g)
    (hH : Window H) (lh : ∀ x, |h x| ≤ H x) (lk : ∀ x, |k x| ≤ H x) :
    |S f g h k| ≤ Real.sqrt (S f f H H) * Real.sqrt (S g g H H) := by
  have pH (x : Space) : 0 ≤ H x := (abs_nonneg _).trans (lh x)
  have hh : Window h := hH.dominated fun x => (lh x).trans (le_abs_self _)
  have hk : Window k := hH.dominated fun x => (lk x).trans (le_abs_self _)
  have hA := hS.nonneg f H H hf hH hH pH pH
  have hB := hS.nonneg g H H hg hH hH pH pH
  have hy {t : ℝ} (ht : 0 < t) : 2 * |S f g h k| ≤ t * S f f H H + t⁻¹ * S g g H H := by
    refine (hS.young ht hf hg hh hk).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (hS.mono hf hh.abs hk.abs hH hH (fun _ => abs_nonneg _)
        (fun _ => abs_nonneg _) lh lk) ht.le
    · exact mul_le_mul_of_nonneg_left (hS.mono hg hh.abs hk.abs hH hH (fun _ => abs_nonneg _)
        (fun _ => abs_nonneg _) lh lk) (inv_pos.mpr ht).le
  have hq (t : ℝ) : 0 ≤ S f f H H * (t*t) + (-(2 * |S f g h k|)) * t + S g g H H := by
    rcases lt_or_ge 0 t with ht | ht
    · have := mul_le_mul_of_nonneg_right (hy ht) ht.le
      rw [add_mul,mul_right_comm t⁻¹,inv_mul_cancel₀ ht.ne',one_mul] at this
      linarith
    · have := mul_nonneg hA (mul_self_nonneg t)
      have := mul_nonneg (abs_nonneg (S f g h k)) (neg_nonneg.mpr ht)
      linarith
  have hd := discrim_le_zero hq
  rw [← Real.sqrt_mul hA,← abs_abs (S f g h k),← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by unfold discrim at hd; linarith)

/-- All four windows below one window. -/
theorem Positive.abs_le_diagonal (hS : Positive S) (hH : Window H) (lf : ∀ x, |f x| ≤ H x)
    (lg : ∀ x, |g x| ≤ H x) (lh : ∀ x, |h x| ≤ H x) (lk : ∀ x, |k x| ≤ H x) :
    |S f g h k| ≤ S H H H H := by
  have hw {u : Space → ℝ} (lu : ∀ x, |u x| ≤ H x) : Window u :=
    hH.dominated fun x => (lu x).trans (le_abs_self _)
  have hl {u : Space → ℝ} (lu : ∀ x, |u x| ≤ H x) : S u u H H ≤ S H H H H := by
    have pH (x : Space) : 0 ≤ H x := (abs_nonneg _).trans (lu x)
    have := hS.abs_le (h := u) (k := u) hH hH hH lu lu
    rw [Real.mul_self_sqrt (hS.nonneg H H H hH hH hH pH pH),hS.pair] at this
    exact (le_abs_self _).trans this
  have pH (x : Space) : 0 ≤ H x := (abs_nonneg _).trans (lf x)
  refine (hS.abs_le (hw lf) (hw lg) hH lh lk).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt (hl lf)) (Real.sqrt_le_sqrt (hl lg)) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq ?_
  exact Real.mul_self_sqrt (hS.nonneg H H H hH hH hH pH pH)

/-- The heights of the four windows factor out. -/
theorem Positive.abs_le_scale (hS : Positive S) (hH : Window H) {a b c e : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (lf : ∀ x, |f x| ≤ a * H x)
    (lg : ∀ x, |g x| ≤ b * H x) (lh : ∀ x, |h x| ≤ c * H x) (lk : ∀ x, |k x| ≤ e * H x) :
    |S f g h k| ≤ a * b * c * e * S H H H H := by
  have hz {u : Space → ℝ} (lu : ∀ x, |u x| ≤ 0 * H x) : u = 0 := funext fun x =>
    abs_nonpos_iff.mp ((lu x).trans_eq (zero_mul _))
  have hd {u : Space → ℝ} {t : ℝ} (ht : 0 < t) (lu : ∀ x, |u x| ≤ t * H x) :
      (∀ x, |(t⁻¹ • u) x| ≤ H x) ∧ u = t • (t⁻¹ • u) := by
    refine ⟨fun x => ?_,by rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
    exact lu x
  rcases ha.eq_or_lt with rfl | ha
  · simp [hz lf]
  rcases hb.eq_or_lt with rfl | hb
  · simp [hz lg]
  rcases hc.eq_or_lt with rfl | hc
  · simp [hz lh]
  rcases he.eq_or_lt with rfl | he
  · simp [hz lk]
  obtain ⟨l1,e1⟩ := hd ha lf
  obtain ⟨l2,e2⟩ := hd hb lg
  obtain ⟨l3,e3⟩ := hd hc lh
  obtain ⟨l4,e4⟩ := hd he lk
  have hm := hS.abs_le_diagonal hH l1 l2 l3 l4
  rw [e1,e2,e3,e4]
  generalize a⁻¹ • f = F at *
  generalize b⁻¹ • g = G at *
  generalize c⁻¹ • h = P at *
  generalize e⁻¹ • k = K at *
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha,abs_of_pos hb,
    abs_of_pos hc,abs_of_pos he]
  have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ a*b*c*e)
  linarith

/-- Exchange inside the second pair. -/
theorem Positive.swap_right (hS : Positive S) (f g h k : Space → ℝ) :
    S f g h k = S f g k h := by rw [hS.pair,hS.swap,hS.pair]

/-- One dominating window controls the form. -/
theorem Positive.le_diagonal (hS : Positive S) (hH : Window H)
    (lf : ∀ x, |f x| ≤ H x) : S f f H H ≤ S H H H H := by
  have pH (x : Space) : 0 ≤ H x := (abs_nonneg _).trans (lf x)
  have := hS.abs_le (h := f) (k := f) hH hH hH lf lf
  rw [Real.mul_self_sqrt (hS.nonneg H H H hH hH hH pH pH),hS.pair] at this
  exact (le_abs_self _).trans this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
