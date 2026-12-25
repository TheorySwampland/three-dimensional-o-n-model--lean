module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Laplace

/-! Changes of variables in the form of a homogeneous limit: dilations by powers of two,
continuity under uniform convergence, and translations by all vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Filter
open scoped ContDiff Laplacian Topology

variable {S : Form} {f g h k : Space → ℝ}

/-- The indicator of a ball. -/
def disk (R : ℝ) (x : Space) : ℝ := if ‖x‖ ≤ R then 1 else 0

theorem disk_nonneg (R : ℝ) (x : Space) : 0 ≤ disk R x := by unfold disk; split_ifs <;> simp

theorem disk_le_one (R : ℝ) (x : Space) : disk R x ≤ 1 := by unfold disk; split_ifs <;> simp

theorem disk_one {R : ℝ} {x : Space} (h : ‖x‖ ≤ R) : disk R x = 1 := ite_eq_left h

theorem disk_zero {R : ℝ} {x : Space} (h : R < ‖x‖) : disk R x = 0 := ite_eq_right (not_le.mpr h)

theorem disk_mono {R T : ℝ} (h : R ≤ T) (x : Space) : disk R x ≤ disk T x := by
  by_cases hx : ‖x‖ ≤ R
  · rw [disk_one hx,disk_one (hx.trans h)]
  · rw [disk_zero (not_le.mp hx)]; exact disk_nonneg _ _

theorem disk_window (R : ℝ) : Window (disk R) :=
  .of_le (C := 1) (fun x => by rw [abs_of_nonneg (disk_nonneg R x)]; exact disk_le_one R x)
    fun _ hx => not_lt.mp fun h => hx (disk_zero h)

theorem window_of_disk {R C : ℝ} (h : ∀ x, |f x| ≤ C * disk R x) : Window f :=
  (disk_window R).smul C |>.dominated fun x => (h x).trans (le_abs_self _)

theorem le_disk {R C : ℝ} (hc : ∀ x, |f x| ≤ C) (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (x : Space) :
    |f x| ≤ C * disk R x := by
  by_cases hx : f x = 0
  · rw [hx,abs_zero]; exact mul_nonneg ((abs_nonneg _).trans (hc x)) (disk_nonneg R x)
  · rw [disk_one (hs x hx),mul_one]; exact hc x

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Window.exists_disk
    (hf : Window f) : ∃ R₀ C : ℝ, 0 ≤ R₀ ∧ 0 ≤ C ∧ ∀ R, R₀ ≤ R → ∀ x, |f x| ≤ C * disk R x := by
  obtain ⟨K,C,h⟩ := hf
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0).1
  refine ⟨max K 0,C,le_max_right _ _,hC,fun R hR x => (le_disk (R := K) (fun x => (h x).1)
    (fun x hx => not_lt.mp fun hk => hx ((h x).2 hk)) x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (disk_mono ((le_max_left _ _).trans hR) x) hC

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Window.affine
    (hf : Window f) {s : ℝ} (hs : s ≠ 0) (a : Space) : Window fun x => f (s • x - a) := by
  obtain ⟨K,C,h⟩ := hf
  refine ⟨|s|⁻¹ * (K + ‖a‖),C,fun x => ⟨(h _).1,fun hx => (h _).2 ?_⟩⟩
  have h0 : 0 < |s| := abs_pos.mpr hs
  have h1 : K + ‖a‖ < |s| * ‖x‖ := by rwa [inv_mul_lt_iff₀ h0] at hx
  have h2 := norm_sub_norm_le (s • x) a
  rw [norm_smul,Real.norm_eq_abs] at h2
  linarith

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Smooth.affine
    (hf : Smooth f) {s : ℝ} (hs : s ≠ 0) (a : Space) : Smooth fun x => f (s • x - a) := by
  obtain ⟨K,C,h⟩ := hf.window.affine hs a
  refine ⟨hf.smooth.comp ((contDiff_const_smul s).sub contDiff_const),
    HasCompactSupport.intro (isCompact_closedBall (0:Space) K) fun x hx => (h x).2 ?_⟩
  simpa using hx

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Smooth.shifted
    (hf : Smooth f) (y : Space) : Smooth fun x => f (x - y) := by
  simpa using hf.affine one_ne_zero y

theorem _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Smooth.radius
    (hf : Smooth f) : ∃ R, 0 ≤ R ∧ ∀ x, f x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R,C,pR,_,h⟩ := hf.window.exists_disk
  refine ⟨R,pR,fun x hx => not_lt.mp fun hn => hx (abs_nonpos_iff.mp ?_)⟩
  have := h R le_rfl x
  rwa [disk_zero hn,mul_zero] at this

/-- Dilation by a power of two. -/
theorem dilate (hS : Homogeneous S) (n : ℕ) (hf : Window f) (hg : Window g) (hh : Window h)
    (hk : Window k) : S f g h k = 1024^n * S (fun x => f ((2:ℝ)^n • x - 0))
      (fun x => g ((2:ℝ)^n • x - 0)) (fun x => h ((2:ℝ)^n • x - 0))
      (fun x => k ((2:ℝ)^n • x - 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (2:ℝ)^(n+1) ≠ 0 := by positivity
    have := hS.scale _ _ _ _ (hf.affine hp 0) (hg.affine hp 0) (hh.affine hp 0) (hk.affine hp 0)
    have he (x : Space) : (2:ℝ)^(n+1) • (1/2:ℝ) • x = (2:ℝ)^n • x := by
      rw [smul_smul]; congr 1; ring
    simp only [he] at this
    rw [ih,this,← mul_assoc,← pow_succ]

/-- Translation by a dyadic vector. -/
theorem slide (hS : Homogeneous S) (m : ℕ) (a : Fin 3 → ℤ) (hf : Window f) (hg : Window g)
    (hh : Window h) (hk : Window k) : S (fun x => f (x - dyadic m a)) (fun x => g (x - dyadic m a))
      (fun x => h (x - dyadic m a)) (fun x => k (x - dyadic m a)) = S f g h k := by
  have hw {u : Space → ℝ} (hu : Window u) : Window fun x => u (x - dyadic m a) := by
    simpa using hu.affine one_ne_zero (dyadic m a)
  have := hS.shift m a _ _ _ _ (hw hf) (hw hg) (hw hh) (hw hk)
  simpa only [add_sub_cancel_right] using this.symm

theorem sub_first (S : Form) (f f' g h k : Space → ℝ) :
    S (f - f') g h k = S f g h k - S f' g h k := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ f']
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

/-- Uniform convergence in a ball. -/
def Close {ι : Type*} (l : Filter ι) (G : ι → Space → ℝ) (f : Space → ℝ) (R : ℝ) : Prop :=
  (∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C * disk R x) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, |G i x - f x| ≤ ε * disk R x

/-- The form is continuous under uniform convergence. -/
theorem close_tendsto (hS : Homogeneous S) {ι : Type*} {l : Filter ι}
    {F G H K : ι → Space → ℝ} {R : ℝ} (hf : Close l F f R) (hg : Close l G g R)
    (hh : Close l H h R) (hk : Close l K k R) :
    Tendsto (fun i => S (F i) (G i) (H i) (K i)) l (𝓝 (S f g h k)) := by
  obtain ⟨⟨A,pA,hA⟩,hf⟩ := hf
  obtain ⟨⟨B,pB,hB⟩,hg⟩ := hg
  obtain ⟨⟨C,pC,hC⟩,hh⟩ := hh
  obtain ⟨⟨D,pD,hD⟩,hk⟩ := hk
  have pM : 0 ≤ S (disk R) (disk R) (disk R) (disk R) :=
    hS.nonneg _ _ _ (disk_window R) (disk_window R) (disk_window R) (disk_nonneg R) (disk_nonneg R)
  set M := S (disk R) (disk R) (disk R) (disk R)
  set E := (1*(B+1)*(C+1)*(D+1) + A*1*(C+1)*(D+1) + A*B*1*(D+1) + A*B*C*1) * M
  have pE : 0 ≤ E := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < min 1 (ε/(E+1)) := by positivity
  filter_upwards [hf _ hδ,hg _ hδ,hh _ hδ,hk _ hδ] with i h1 h2 h3 h4
  set δ := min 1 (ε/(E+1))
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hb {U u : Space → ℝ} {c : ℝ} (hu : ∀ x, |u x| ≤ c * disk R x)
      (hU : ∀ x, |U x - u x| ≤ δ * disk R x) (x : Space) : |U x| ≤ (c+1) * disk R x := by
    have := mul_le_mul_of_nonneg_right hd1 (disk_nonneg R x)
    have := abs_sub_abs_le_abs_sub (U x) (u x)
    linarith [hu x,hU x]
  have hs {a b c e : Space → ℝ} {α β γ ε : ℝ} (pα : 0 ≤ α) (pβ : 0 ≤ β) (pγ : 0 ≤ γ) (pε : 0 ≤ ε)
      (ha : ∀ x, |a x| ≤ α * disk R x) (hb : ∀ x, |b x| ≤ β * disk R x)
      (hc : ∀ x, |c x| ≤ γ * disk R x) (he : ∀ x, |e x| ≤ ε * disk R x) :
      |S a b c e| ≤ α*β*γ*ε*M := hS.abs_le_scale (disk_window R) pα pβ pγ pε ha hb hc he
  have e1 := hs (a := F i - f) hδ.le (by positivity) (by positivity) (by positivity) h1 (hb hB h2)
    (hb hC h3) (hb hD h4)
  have e2 := hs (b := G i - g) pA hδ.le (by positivity) (by positivity) hA h2 (hb hC h3) (hb hD h4)
  have e3 := hs (c := H i - h) pA pB hδ.le (by positivity) hA hB h3 (hb hD h4)
  have e4 := hs (e := K i - k) pA pB pC hδ.le hA hB hC h4
  have he : S (F i) (G i) (H i) (K i) - S f g h k = (S (F i - f) (G i) (H i) (K i) +
      S f (G i - g) (H i) (K i)) + (S f g (H i - h) (K i) + S f g h (K i - k)) := by
    rw [sub_first]; simp only [map_sub,LinearMap.sub_apply]; ring
  rw [Real.dist_eq,he]
  have h5 : |(S (F i - f) (G i) (H i) (K i) + S f (G i - g) (H i) (K i)) +
      (S f g (H i - h) (K i) + S f g h (K i - k))| ≤ δ * E :=
    (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2))
      ((abs_add_le _ _).trans (add_le_add e3 e4))).trans_eq (by ring))
  refine h5.trans_lt ?_
  have h6 : δ * (E+1) ≤ ε := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (ε/(E+1))) (by positivity : 0 ≤ E+1)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  linarith

theorem close_const {ι : Type*} (l : Filter ι) (hf : Window f) :
    ∃ R₀, ∀ R, R₀ ≤ R → Close l (fun _ => f) f R := by
  obtain ⟨R₀,C,_,hC,h⟩ := hf.exists_disk
  exact ⟨R₀,fun R hR => ⟨⟨C,hC,h R hR⟩,fun ε hε => .of_forall fun _ x => by
    rw [sub_self,abs_zero]; exact mul_nonneg hε.le (disk_nonneg R x)⟩⟩

/-- The translates of a smooth function vary continuously. -/
theorem close_shift (hf : Smooth f) (y₀ : Space) :
    ∃ R₀, ∀ R, R₀ ≤ R → Close (𝓝 y₀) (fun y x => f (x - y)) (fun x => f (x - y₀)) R := by
  obtain ⟨R₀,C,_,hC,h⟩ := hf.window.exists_disk
  have hz {x : Space} (hx : R₀ < ‖x‖) : f x = 0 := by
    have := h R₀ le_rfl x
    rw [disk_zero hx,mul_zero] at this
    exact abs_nonpos_iff.mp this
  have hu : UniformContinuous f := hf.compact.uniformContinuous_of_continuous hf.smooth.continuous
  have hn {R : ℝ} (hR : R₀ + ‖y₀‖ + 1 ≤ R) {x y : Space} (hy : dist y y₀ < 1) (hx : R < ‖x‖) :
      f (x - y) = 0 := hz (by
    have h1 := norm_sub_norm_le x y
    have h2 := norm_sub_norm_le y y₀
    rw [dist_eq_norm] at hy
    linarith)
  refine ⟨R₀ + ‖y₀‖ + 1,fun R hR => ⟨⟨C,hC,le_disk (fun x => ?_) fun x hx => ?_⟩,fun ε hε => ?_⟩⟩
  · exact (h R₀ le_rfl _).trans (mul_le_of_le_one_right hC (disk_le_one _ _))
  · exact not_lt.mp fun hn' => hx (hn hR (by simp) hn')
  · obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu ε hε
    filter_upwards [Metric.ball_mem_nhds y₀ (lt_min hδ one_pos)] with y hy
    have hy : dist y y₀ < min δ 1 := hy
    refine le_disk (fun x => ?_) fun x hx => not_lt.mp fun hn' => hx ?_
    · rw [← Real.dist_eq]
      refine (hd ?_).le
      rw [dist_sub_left]
      exact hy.trans_le (min_le_left _ _)
    · rw [hn hR (hy.trans_le (min_le_right _ _)) hn',hn hR (by simp) hn',sub_zero]

theorem exists_dyadic (y : Space) :
    ∃ a : ℕ → Fin 3 → ℤ, Tendsto (fun m => dyadic m (a m)) atTop (𝓝 y) := by
  refine ⟨fun m i => ⌊y i * 2^m⌋,?_⟩
  have h : Tendsto (fun m : ℕ => fun i : Fin 3 => (⌊y i * 2^m⌋ : ℝ) / 2^m) atTop (𝓝 y.ofLp) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)))
    have hp : (0:ℝ) < 2^m := by positivity
    have h1 := Int.floor_le (y i * 2^m)
    have h2 := Int.lt_floor_add_one (y i * 2^m)
    rw [Real.dist_eq,one_div,inv_pow,← one_div,abs_le,div_sub' hp.ne',← neg_div,
      div_le_div_iff_of_pos_right hp,div_le_div_iff_of_pos_right hp]
    constructor <;> linarith
  exact ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).tendsto _).comp h

/-- Translation by a real vector for smooth functions. -/
theorem move (hS : Homogeneous S) (hf : Smooth f) (hg : Smooth g) (hh : Smooth h) (hk : Smooth k)
    (y : Space) : S (fun x => f (x - y)) (fun x => g (x - y)) (fun x => h (x - y))
      (fun x => k (x - y)) = S f g h k := by
  obtain ⟨a,ha⟩ := exists_dyadic y
  obtain ⟨A,hA⟩ := close_shift hf y
  obtain ⟨B,hB⟩ := close_shift hg y
  obtain ⟨C,hC⟩ := close_shift hh y
  obtain ⟨D,hD⟩ := close_shift hk y
  have := (close_tendsto hS (hA (max (max A B) (max C D)) (by simp))
    (hB _ (by simp)) (hC _ (by simp)) (hD _ (by simp))).comp ha
  refine tendsto_nhds_unique this (tendsto_const_nhds.congr fun m => ?_)
  exact (slide hS m (a m) hf.window hg.window hh.window hk.window).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
