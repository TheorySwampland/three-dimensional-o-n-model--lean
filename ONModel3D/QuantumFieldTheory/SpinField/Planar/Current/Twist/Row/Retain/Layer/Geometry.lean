module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer.Definition

/-! Locality of a nonlinear height and invariance under the next
wave. After replacement the composition splits into the coarser
height, the new single tilt and the fixed finer transformations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

def drift (p : Layer) := error p.δ p.k₀ p.J p.s

theorem Valid.relax (hp : p.Valid) : p.δ + 1/(p.k₀:ℝ)^2 ≤ 1/10000 :=
  hp.small.trans (by norm_num)

theorem Valid.θ_pos (hp : p.Valid) : 0 < p.θ :=
  div_pos hp.positive (Nat.cast_pos.mpr hp.long)

theorem Valid.θ_le (hp : p.Valid) : p.θ ≤ p.δ :=
  div_le_self hp.positive.le (by exact_mod_cast hp.long)

theorem Valid.θ_small (hp : p.Valid) : 12*p.θ ≤ 1/10 := by
  linarith only [hp.θ_le,hp.small,show (0:ℝ) ≤ 1/(p.k₀:ℝ)^2 by positivity]

theorem Valid.θ_sum (hp : p.Valid) (hj : j ≤ p.k) : p.θ * j ≤ p.δ := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hp.θ_pos.le).trans_eq ?_
  exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hp.long).ne'

theorem Valid.drift_le (hp : p.Valid) : p.drift ≤ 1/1000000 :=
  (error_bounds hp.positive.le hp.long (le_refl (layers p.k p.s)) p.J p.k₀).2.trans hp.small

theorem Valid.base (hp : p.Valid) (ω : Table) : Variation (p.initial ω) p.s.v
    (variationCost p.δ (1/(p.k₀:ℝ)^2) p.J) := by
  obtain ⟨X,η,N,h,hF⟩ := hp.schedule
  have he := Surface.before h hF hp.short hp.long hp.positive.le (by linarith only [hp.small]) ω
  rw [ite_eq_left hp.kind] at he
  exact he

theorem Valid.gradient_pos (hp : p.Valid) (ω : Table) : 0 < ‖p.gradient ω‖ :=
  (hp.base ω).pos _

theorem Valid.variation (hp : p.Valid) (hj : j ≤ p.k) (ω : Table) :
    Variation (p.level j ω) (p.index j) 1 := by
  have he := hp.base ω
  refine (he.waves (hj.trans hp.le) hp.positive.le (by positivity) hp.θ_pos.le hp.θ_le
    hp.θ_small ω).mono ?_
  refine (cost_anti p.δ (by positivity : 0 ≤ 1/(p.k₀:ℝ)^2)
    (Nat.zero_le (p.J+j))).trans ?_
  rw [variationCost,pow_zero,mul_one]
  linarith only [hp.small]

theorem Valid.control (hp : p.Valid) (hj : j ≤ p.k) (ω : Table)
    (hx : ‖x-p.origin‖ ≤ 31*p.size 0) :
    ‖fderiv ℝ (p.level j ω) x - p.gradient ω‖ ≤ 3100*p.drift*‖p.gradient ω‖ := by
  obtain ⟨X,η,N,h,hF⟩ := hp.schedule
  rw [hp.partial_eq]
  exact Surface.partial_gradient h hF hp.short hp.long hp.positive.le hp.relax
    (hp.layers_eq.symm ▸ hj) ω hx

theorem Valid.slope_le (hp : p.Valid) (hj : j ≤ p.k) (ω : Table)
    (hx : ‖x-p.origin‖ ≤ 31*p.size 0) :
    ‖p.gradient ω‖ ≤ 2*‖fderiv ℝ (p.level j ω) x‖ := by
  obtain ⟨X,η,N,h,hF⟩ := hp.schedule
  rw [hp.partial_eq]
  exact Surface.old_le_new h hF hp.short hp.long hp.positive.le hp.relax
    (hp.layers_eq.symm ▸ hj) ω hx

theorem Valid.lip (hp : p.Valid) (hj : j ≤ p.k) (ω : Table) {y : Space}
    (hx : ‖x-p.origin‖ ≤ 31*p.size 0) (hy : ‖y-p.origin‖ ≤ 31*p.size 0) :
    |p.level j ω x - p.level j ω y| ≤ 2 * ‖p.gradient ω‖ * ‖x-y‖ := by
  obtain ⟨X,η,N,h,hF⟩ := hp.schedule
  rw [hp.partial_eq]
  exact Surface.partial_lipschitz h hF hp.short hp.long hp.positive.le hp.relax
    (hp.layers_eq.symm ▸ hj) ω hx hy

theorem Valid.difference (hp : p.Valid) (hh : h ≤ j) (hj : j ≤ p.k) (ω : Table)
    (hx : ‖x-p.origin‖ ≤ 16*p.size 0) :
    |p.level j ω x - p.level h ω x| ≤ p.size h * ‖p.gradient ω‖ := by
  obtain ⟨X,η,N,hL,hF⟩ := hp.schedule
  rw [hp.partial_eq,hp.partial_eq h]
  refine (Surface.intermediate hL hF hp.short hp.long hp.positive.le hp.relax ω hh
    (hp.layers_eq.symm ▸ hj) hx).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (p.size_pos h).le
    (by linarith only [hp.drift_le] : 24 * p.drift ≤ 1)) (norm_nonneg _)

def replace (p : Layer) (h : ℕ) (ω : Table) (c : Coeff) : Table :=
  Function.update ω (p.index h) c

def suffix (p : Layer) (h j : ℕ) (ω : Table) :=
  block ω p.θ (p.index h - 1) (j-(h+1))

def current (p : Layer) (h : ℕ) (ω : Table) (c : Coeff) :=
  p.level h ω ∘ phi c p.θ (p.size h)

theorem Valid.initial_replace (hp : p.Valid) (ω : Table) (h : ℕ) (c : Coeff) :
    p.initial (p.replace h ω c) = p.initial ω := by
  obtain ⟨X,η,N,hL,_⟩ := hp.schedule
  refine Surface.level_congr (hL.sublist (List.sublist_append_left _ _)) hp.short ?_ _ _
  intro t ht i hi _
  have ho := (List.pairwise_append.mp hL.ordered).2.2 t ht p.s List.mem_cons_self
  apply Function.update_of_ne
  unfold index
  have := ho.1
  omega

theorem Valid.gradient_replace (hp : p.Valid) (ω : Table) (h : ℕ) (c : Coeff) :
    p.gradient (p.replace h ω c) = p.gradient ω := by
  rw [gradient,hp.initial_replace,gradient]

theorem Valid.level_replace (hp : p.Valid) (hh : h ≤ p.k) (ω : Table) (c : Coeff) :
    p.level h (p.replace h ω c) = p.level h ω := by
  rw [level,level,hp.initial_replace]
  have hi : p.index h + h ≤ p.s.v := (Nat.sub_add_cancel (hh.trans hp.le)).le
  funext x
  exact congrArg (p.initial ω) (block_congr hi (fun n hn _ =>
    Function.update_of_ne hn.ne' _ _) _ x)

theorem Valid.peel (hp : p.Valid) (hh : h < j) (hj : j ≤ p.k) (ω : Table) (c : Coeff) :
    p.level j (p.replace h ω c) = p.current h ω c ∘ p.suffix h j ω := by
  have hb : h ≤ p.k := hh.le.trans hj
  have hs : j-(h+1) ≤ p.index h - 1 := by
    unfold index
    have := hp.le
    omega
  have hz : p.suffix h j (p.replace h ω c) = p.suffix h j ω := by
    funext x
    apply block_congr (u := 0) (by omega : 0+(j-(h+1)) ≤ p.index h - 1)
    intro n _ hn
    apply Function.update_of_ne
    have hi : 0 < p.index h := Nat.sub_pos_of_lt (hh.trans_le (hj.trans hp.le))
    omega
  funext x
  have he : p.level j (p.replace h ω c) x = p.level h (p.replace h ω c)
      (phi (p.replace h ω c (p.index h)) p.θ (p.size h)
        (p.suffix h j (p.replace h ω c) x)) := by
    change p.initial _ (block _ _ _ j x) = _
    rw [show block (p.replace h ω c) p.θ p.s.v j x =
      block (p.replace h ω c) p.θ p.s.v (h+(j-(h+1)+1)) x by
        rw [show h+(j-(h+1)+1) = j by omega],block_add,block_succ]
    rfl
  rw [he,hp.level_replace hb,hz]
  simp only [replace,Function.update_self,current,Function.comp_apply]

theorem Valid.current_eq (hp : p.Valid) (hh : h < p.k) (ω : Table) (c : Coeff) :
    p.level (h+1) (p.replace h ω c) = p.current h ω c := by
  rw [hp.peel (Nat.lt_succ_self h) hh]
  funext x
  simp [suffix]

theorem continuous_level (p : Layer) (j : ℕ) :
    Continuous (fun u : Table × Space => p.level j u.1 u.2) :=
  (Surface.continuous_level p.diff.continuous p.δ p.k₀ p.k p.old).comp
    (continuous_fst.prodMk (continuous_block p.θ p.s.v j))

theorem continuous_initial_derivative (p : Layer) :
    Continuous (fun u : Table × Space => fderiv ℝ (p.initial u.1) u.2) := by
  refine ((p.smooth.comp (continuous_compose p.δ p.k₀ p.k p.old)).clm_comp
    (continuous_fderiv_compose p.δ p.k₀ p.k p.old)).congr fun u => ?_
  exact (fderiv_comp u.2 (p.diff _) (differentiable_compose u.1 p.δ p.k₀ p.k p.old u.2)).symm

theorem continuous_derivative (p : Layer) (j : ℕ) (ω : Table) :
    Continuous (fderiv ℝ (p.level j ω)) := by
  have hf : Continuous (fderiv ℝ (p.initial ω)) :=
    p.continuous_initial_derivative.comp (continuous_const.prodMk continuous_id)
  have hg : Differentiable ℝ (p.initial ω) :=
    p.diff.comp
      (differentiable_compose ω p.δ p.k₀ p.k p.old)
  have hb := differentiable_block ω p.θ p.s.v j
  have hc : Continuous (fderiv ℝ (block ω p.θ p.s.v j)) :=
    (continuous_fderiv_block p.θ p.s.v j).comp (continuous_const.prodMk continuous_id)
  refine ((hf.comp hb.continuous).clm_comp hc).congr fun x => ?_
  exact (fderiv_comp x (hg _) (hb x)).symm

def event (p : Layer) {I : Type} (loc : I → Site) (j : ℕ) (b : Site) (w : List I) : Set Table :=
  {ω | p.fine j → p.near j b ∧ p.passes loc j ω b w}

theorem continuous_gradient (p : Layer) : Continuous p.gradient :=
  p.continuous_initial_derivative.comp (continuous_id.prodMk continuous_const)

theorem measurable_event (p : Layer) (loc : I → Site) (j : ℕ) (b : Site) (w : List I) :
    MeasurableSet (p.event loc j b w) := by
  by_cases hf : p.fine j
  · by_cases hn : p.near j b
    · simp only [event,hf,hn,true_implies,true_and,passes]
      have : OpensMeasurableSpace Coeff := inferInstance
      have : SecondCountableTopology Coeff := inferInstance
      have : OpensMeasurableSpace Table := Pi.opensMeasurableSpace
      have hm (x : Space) : Measurable (fun ω => p.level j ω x) :=
        ((p.continuous_level j).comp (continuous_id.prodMk continuous_const)).measurable
      apply measurableSet_first
      intro z
      by_cases hz : Inside p.origin (8 * p.size 0) (point (loc z))
      · simp only [Function.comp_apply,safe,hz,true_implies]
        exact measurableSet_le (hm _) ((hm _).add ((p.continuous_gradient.norm.measurable).const_mul _))
      simp [safe,hz,-size_zero]
    simp [event,hf,hn]
  simp [event,hf]

theorem Valid.event_replace (hp : p.Valid) (hj : j ≤ p.k) (ω : Table) (c : Coeff) :
    p.replace j ω c ∈ p.event loc j b w ↔ ω ∈ p.event loc j b w := by
  simp only [event,Set.mem_ofPred_eq,passes,safe,Function.comp_def,hp.level_replace hj,
    hp.gradient_replace]

theorem near.bound (hn : p.near j b) : ‖point b - p.origin‖ ≤ 3 * p.size 0 := by
  exact (Inside.norm_sub hn).trans (by linarith only [p.size_le j])

theorem near.center (hn : p.near j b) : ‖Height.center (p.index j) b - p.origin‖ ≤
    4 * p.size 0 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (point b) _).trans ?_
  rw [norm_sub_rev _ (point b)]
  have he : ‖point b - Height.center (p.index j) b‖ ≤ p.size j := center_near _ _
  linarith only [hn.bound,he,p.size_le j]

theorem near.of_tile (p : Layer) (j : ℕ) (hb : tile p.s.v b = tile p.s.v p.anchor) :
    p.near j b := by
  rw [near,origin,← center_congr hb,size_zero]
  exact (inside_cell _ _).mono (le_add_of_nonneg_right (p.size_pos _).le)

theorem Valid.widen (hp : p.Valid) (hb : tile p.s.v b = tile p.s.v p.anchor)
    (he : screen loc p.K 3 p.s (Surface.level p.F ω p.δ p.k₀ p.k (p.old ++ [p.s]))
      ‖p.gradient ω‖ b w) : ω ∈ p.event loc p.k b w := by
  have hn := near.of_tile p p.k hb
  have hs : p.index p.k = p.s.u := by unfold index; have := hp.length; omega
  have h₀ := p.size_pos 0
  have hh := hp.lip le_rfl ω (x := Height.center (p.index p.k) b) (y := point b)
    (by linarith only [hn.center,h₀]) (by linarith only [hn.bound,h₀])
  have ht := mul_le_mul_of_nonneg_left (center_near (p.index p.k) b)
    (show (0:ℝ) ≤ 2*‖p.gradient ω‖ by positivity)
  rw [norm_sub_rev] at ht
  have hk : p.size p.k = (2:ℝ)^p.s.u := by rw [size,hs]
  rw [hs] at hh ht
  rw [hp.last] at hh
  have hw := screen_wide (A₁ := 30) he (by
    linarith only [(abs_le.mp hh).2,ht,mul_nonneg
      (by positivity : 0 ≤ (2:ℝ)^p.s.u) (norm_nonneg (p.gradient ω))])
  refine fun _ => ⟨hn,?_⟩
  simpa only [passes,hit,safe,origin,Function.comp_def,size_zero,hk,hp.last,
    ← center_congr hb] using! hw

theorem Valid.exp_le (hp : p.Valid) {n : ℕ} (hn : n ≤ p.k)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 24) :
    Real.exp (c*p.θ*n) ≤ 2 := by
  have hd : p.δ ≤ 1/1000000 := by
    linarith only [hp.small,show 0 ≤ 1/(p.k₀:ℝ)^2 by positivity]
  have ht : c*p.θ*n ≤ 1/2 := by
    rw [mul_assoc]
    have hh := mul_le_mul_of_nonneg_left ((hp.θ_sum hn).trans hd) hc
    linarith only [hh,hc']
  exact (Real.exp_le_exp.mpr ht).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).trans_eq (by norm_num))

theorem Valid.suffix_le (hp : p.Valid) (hj : j ≤ p.k) (h : ℕ) (ω : Table) (x y : Space) :
    ‖p.suffix h j ω x - p.suffix h j ω y‖ ≤ 2 * ‖x-y‖ := by
  refine (norm_block_lipschitz ω hp.θ_pos.le _ _ x y).trans ?_
  exact mul_le_mul_of_nonneg_right
    (hp.exp_le ((Nat.sub_le _ _).trans hj) (by norm_num) (by norm_num)) (norm_nonneg _)

theorem Valid.suffix_ge (hp : p.Valid) (hj : j ≤ p.k) (h : ℕ) (ω : Table) (x y : Space) :
    ‖x-y‖ ≤ 2 * ‖p.suffix h j ω x - p.suffix h j ω y‖ := by
  refine (norm_block_lower ω hp.θ_pos.le (hp.θ_small.trans (by norm_num)) (p.index h-1) (j-(h+1)) x y).trans ?_
  exact mul_le_mul_of_nonneg_right
    (hp.exp_le ((Nat.sub_le _ _).trans hj) (by norm_num) (by norm_num)) (norm_nonneg _)

theorem Valid.suffix_sub (hp : p.Valid) (hj : j ≤ p.k) (h : ℕ) (ω : Table) (x : Space) :
    ‖p.suffix h j ω x - x‖ ≤ p.size 0 := by
  have hl : 12 * p.θ * ↑(j-(h+1):ℕ) ≤ 1 := by
    rw [mul_assoc]
    linarith only [hp.θ_sum ((Nat.sub_le j (h+1)).trans hj),hp.small,
      show 0 ≤ 1/(p.k₀:ℝ)^2 by positivity]
  refine (norm_block_sub_le ω hp.θ_pos.le _ _ x).trans ?_
  exact (mul_le_of_le_one_left (by positivity) hl).trans
    (dyadic_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))

theorem Valid.current_gradient (hp : p.Valid) (hh : h < j) (hj : j ≤ p.k) (ω : Table)
    (c : Coeff) (hx : ‖x-p.origin‖ ≤ 16*p.size 0) :
    ‖p.gradient ω‖ ≤ 2*‖fderiv ℝ (p.current h ω c) (p.suffix h j ω x)‖ := by
  have hs := hp.slope_le (Nat.le_trans hh hj) (p.replace h ω c)
    (x := p.suffix h j ω x)
    ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans (by
      linarith only [hx,hp.suffix_sub hj h ω x,p.size_pos 0]))
  rw [hp.gradient_replace,hp.current_eq (hh.trans_le hj)] at hs
  exact hs

theorem Valid.partial_variation (hp : p.Valid) (hj : j ≤ p.k) (ω : Table) {n : ℕ}
    (he : p.index j = n+1) :
    Variation (p.level j ω) (n+1) 1 := he ▸ hp.variation hj ω

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
