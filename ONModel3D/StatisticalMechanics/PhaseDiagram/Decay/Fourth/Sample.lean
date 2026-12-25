module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Lattice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Basic

/-! The rescaled lattice forms of summable/average.md as forms in windows of the
physical space, evaluated at the sites divided by `2 ^ k`. The scale factor of
the four infrared units is `2 ^ (-10 k)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f g : Space → ℝ} {k n : ℕ}

/-- A form from a function additive in the first variable, with its symmetries. -/
def ofFun (T : (Space → ℝ) → (Space → ℝ) → (Space → ℝ) → (Space → ℝ) → ℝ)
    (swap : ∀ f g h k, T f g h k = T g f h k) (pair : ∀ f g h k, T f g h k = T h k f g)
    (add : ∀ f f' g h k, T (f+f') g h k = T f g h k + T f' g h k)
    (smul : ∀ (c : ℝ) f g h k, T (c•f) g h k = c * T f g h k) : Form :=
  LinearMap.mk₂ ℝ (fun f g => LinearMap.mk₂ ℝ (fun h k => T f g h k)
      (fun h h' k => by rw [pair,add,pair h,pair h'])
      (fun c h k => by rw [pair,smul,pair h,smul_eq_mul])
      (fun h k k' => by rw [pair,swap,add,swap k,swap k',pair h k,pair h k'])
      (fun c h k => by rw [pair,swap,smul,swap k,pair h k,smul_eq_mul]))
    (fun f f' g => LinearMap.ext₂ fun h k => add f f' g h k)
    (fun c f g => LinearMap.ext₂ fun h k => smul c f g h k)
    (fun f g g' => LinearMap.ext₂ fun h k => by
      simp only [LinearMap.mk₂_apply,LinearMap.add_apply]
      rw [swap,add,swap g,swap g'])
    (fun c f g => LinearMap.ext₂ fun h k => by
      simp only [LinearMap.mk₂_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [swap,smul,swap g])

/-- The values of a window at the sites of scale `k`. -/
def sample (k : ℕ) : (Space → ℝ) →ₗ[ℝ] (Site →₀ ℝ) :=
  ∑ x ∈ box (4^k), (Finsupp.lsingle x).comp (LinearMap.proj (dyadic k x))

theorem sample_apply (k : ℕ) (f : Space → ℝ) (x : Site) :
    sample k f x = if x ∈ box (4^k) then f (dyadic k x) else 0 := by
  classical
  simp only [sample,LinearMap.sum_apply,Finsupp.finsetSum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,Finsupp.lsingle_apply,Finsupp.single_apply]
  exact Finset.sum_ite_eq' _ _ _

theorem mem_box {r : ℕ} {x : Site} : x ∈ box r ↔ ∀ l, |x l| ≤ r := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc,abs_le]

theorem dyadic_apply (k : ℕ) (x : Site) (l : Fin 3) : dyadic k x l = (x l : ℝ) / 2^k := rfl

/-- Sites outside the sampled box are far away. -/
theorem lt_norm_dyadic {x : Site} (hx : x ∉ box (4^k)) : (2:ℝ)^k < ‖dyadic k x‖ := by
  rw [mem_box] at hx
  push Not at hx
  obtain ⟨l,hl⟩ := hx
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (dyadic k x) l)
  rw [dyadic_apply,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^k),
    lt_div_iff₀ (by positivity),← mul_pow]
  norm_num
  exact_mod_cast hl

/-- At large scales every value of a window is sampled. -/
theorem sample_of_support {K : ℝ} (hK : ∀ x, f x ≠ 0 → ‖x‖ ≤ K) (hk : K ≤ 2^k) (x : Site) :
    sample k f x = f (dyadic k x) := by
  rw [sample_apply]
  split_ifs with h
  · rfl
  · by_contra hf
    exact absurd (hK _ (Ne.symm hf)) (not_le.mpr (hk.trans_lt (lt_norm_dyadic h)))

theorem Window.support (hf : Window f) : ∃ K, ∀ x, f x ≠ 0 → ‖x‖ ≤ K := by
  obtain ⟨K,C,h⟩ := hf
  exact ⟨K,fun x hx => not_lt.mp fun hK => hx ((h x).2 hK)⟩

theorem Window.eventually_sample (hf : Window f) :
    ∀ᶠ k in Filter.atTop, ∀ x, sample k f x = f (dyadic k x) := by
  obtain ⟨K,hK⟩ := hf.support
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop K]
    with k hk x using sample_of_support hK hk x

theorem sample_nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ sample k f := fun x => by
  rw [sample_apply]
  split_ifs
  · exact hf _
  · exact le_rfl

/-- The deficit form in infrared units at the scale `2 ^ k`. -/
def scaled (i j : Fin N) (hs : IsSpinSymmetric ν) (k : ℕ) : Form :=
  ofFun (fun f g h l =>
      form i j ν (sample k f) (sample k g) (sample k h) (sample k l) / 1024^k)
    (fun f g h l => by rw [form_swap hs]) (fun f g h l => by rw [form_pair hs])
    (fun f f' g h l => by rw [map_add,form_add,add_div])
    (fun c f g h l => by rw [map_smul,form_smul,mul_div_assoc])

theorem scaled_apply (hs : IsSpinSymmetric ν) (k : ℕ) (f g h l : Space → ℝ) :
    scaled i j hs k f g h l =
      form i j ν (sample k f) (sample k g) (sample k h) (sample k l) / 1024^k := rfl

theorem scaled_positive (hs : IsSpinSymmetric ν)
    (hp : ∀ f h k : Site →₀ ℝ, 0 ≤ h → 0 ≤ k → 0 ≤ form i j ν f f h k) (k : ℕ) :
    Positive (scaled i j hs k) where
  swap f g h l := by rw [scaled_apply,scaled_apply,form_swap hs]
  pair f g h l := by rw [scaled_apply,scaled_apply,form_pair hs]
  nonneg f h l _ _ _ ph pl :=
    div_nonneg (hp _ _ _ (sample_nonneg ph) (sample_nonneg pl)) (by positivity)

theorem norm_le_sum (y : Space) : ‖y‖ ≤ ∑ l, |y l| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun l _ => abs_nonneg _,?_⟩
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  nlinarith [abs_nonneg (y 0),abs_nonneg (y 1),abs_nonneg (y 2),
    mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1)),
    mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 2)),
    mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 2))]

/-- A window of the lattice as a window of the space. -/
def lift (k : ℕ) (a : Site →₀ ℝ) (y : Space) : ℝ := a fun l => ⌊(2:ℝ)^k * y l⌋

theorem lift_dyadic (k : ℕ) (a : Site →₀ ℝ) (x : Site) : lift k a (dyadic k x) = a x := by
  unfold lift
  congr 1
  funext l
  rw [dyadic_apply,mul_div_cancel₀ _ (by positivity),Int.floor_intCast]

theorem sample_lift {a : Site →₀ ℝ} (ha : a.support ⊆ box (4^k)) : sample k (lift k a) = a := by
  ext x
  rw [sample_apply]
  split_ifs with h
  · exact lift_dyadic k a x
  · exact (Finsupp.notMem_support_iff.mp fun hx => h (ha hx)).symm

theorem lift_window (k : ℕ) (a : Site →₀ ℝ) : Window (lift k a) := by
  classical
  obtain ⟨C,hC⟩ := (a.support.image fun x => |a x|).bddAbove
  refine .of_le (C := max C 0) (K := ∑ x ∈ a.support, ∑ l, (|(x l : ℝ)| + 1)) (fun y => ?_)
    fun y hy => ?_
  · by_cases h : a (fun l => ⌊(2:ℝ)^k * y l⌋) = 0
    · rw [lift,h,abs_zero]
      exact le_max_right _ _
    · exact (hC (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finsupp.mem_support_iff.mpr h)))).trans (le_max_left _ _)
  · refine le_trans ?_ (Finset.single_le_sum (f := fun x : Site => ∑ l, (|(x l : ℝ)| + 1))
      (fun x _ => by positivity) (Finsupp.mem_support_iff.mpr hy))
    refine (norm_le_sum y).trans (Finset.sum_le_sum fun l _ => ?_)
    have h1 := Int.floor_le ((2:ℝ)^k * y l)
    have h2 := Int.lt_floor_add_one ((2:ℝ)^k * y l)
    have h3 : |(2:ℝ)^k * y l| ≤ |((⌊(2:ℝ)^k * y l⌋ : ℤ) : ℝ)| + 1 := by
      rw [abs_le]
      have := neg_abs_le ((⌊(2:ℝ)^k * y l⌋ : ℤ) : ℝ)
      have := le_abs_self ((⌊(2:ℝ)^k * y l⌋ : ℤ) : ℝ)
      constructor <;> linarith
    refine le_trans ?_ h3
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one_le_two)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
