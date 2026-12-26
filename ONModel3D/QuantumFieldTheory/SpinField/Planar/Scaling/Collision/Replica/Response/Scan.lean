module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Definition

/-! The insertion on the unexposed Cartesian coordinate is a linear
test. On the residual cube all cosine legs and the center character
are bounded by one, independently of the number of legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open MeasureTheory NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Endpoint.Fold (law first second continuous_first continuous_second)
open Endpoint.Fold.Step (insert insert_cont cost_cont)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {P Q : Test I}

omit [Fintype I] in
theorem continuous_scan (hP : Continuous (Function.uncurry P))
    (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    Continuous (fun z : Sample I =>
      insert g 1 0 p l z.1 (first r z) (second r z) * P z.1 (second r z)) :=
  ((insert_cont g 1 0 p l).comp (continuous_fst.prodMk
    ((continuous_first r).prodMk (continuous_second r)))).mul
      (hP.comp (continuous_fst.prodMk (continuous_second r)))

theorem integrable_scan (hP : Continuous (Function.uncurry P))
    (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    Integrable (fun z : Sample I =>
      insert g 1 0 p l z.1 (first r z) (second r z) * P z.1 (second r z)) (law I) :=
  (continuous_scan g hP r p l).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem scan_perm (P : Test I) (r : I → ℝ) (p : XY.Charge I)
    {l m : List I} (hp : l.Perm m) : scan g P r p l = scan g P r p m := by
  unfold scan
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Endpoint.Fold.Step.insert,Endpoint.Fold.word,(hp.map (first r z)).prod_eq]

theorem scan_zero [DecidableEq I] (P : Test I) (r : I → ℝ) (p : XY.Charge I)
    (a : I) (l : List I) : scan g P (Function.update r a 0) p (a::l) = 0 := by
  simp only [scan,Endpoint.Fold.Step.insert,Endpoint.Fold.word,List.map_cons,List.prod_cons,first,
    Function.update_self,zero_mul,mul_zero,integral_zero]

theorem scan_add (hP : Continuous (Function.uncurry P)) (hQ : Continuous (Function.uncurry Q))
    (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    scan g (fun u y => P u y + Q u y) r p l = scan g P r p l + scan g Q r p l := by
  simp only [scan,mul_add,integral_add (integrable_scan g hP r p l) (integrable_scan g hQ r p l)]

theorem scan_sub (hP : Continuous (Function.uncurry P)) (hQ : Continuous (Function.uncurry Q))
    (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    scan g (fun u y => P u y - Q u y) r p l = scan g P r p l - scan g Q r p l := by
  simp only [scan,mul_sub,integral_sub (integrable_scan g hP r p l) (integrable_scan g hQ r p l)]

theorem scan_const_mul (c : ℝ) (P : Test I) (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    scan g (fun u y => c * P u y) r p l = c * scan g P r p l := by
  simp only [scan,mul_left_comm _ c,integral_const_mul]

theorem scan_mul_const (c : ℝ) (P : Test I) (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    scan g (fun u y => P u y * c) r p l = scan g P r p l * c := by
  simp only [mul_comm _ c,scan_const_mul]

theorem scan_finsetSum {J : Type} (s : Finset J) (F : J → Test I)
    (hF : ∀ i ∈ s, Continuous (Function.uncurry (F i)))
    (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    scan g (fun u y => ∑ i ∈ s, F i u y) r p l = ∑ i ∈ s, scan g (F i) r p l := by
  simp only [scan,Finset.mul_sum,integral_finsetSum _ (fun i hi =>
    integrable_scan g (hF i hi) r p l)]

theorem scan_const (c : ℝ) (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    scan g (fun _ _ => c) r p l = c * scan g 1 r p l := by
  simpa only [Pi.one_apply,mul_one] using scan_const_mul g c 1 r p l

theorem scan_reward_nil (w : I → ℝ) (K ε : ℝ) (r : I → ℝ) (p : XY.Charge I) (l : List I) :
    scan g (reward w K ε []) r p l = K * scan g 1 r p l - ε * scan g (probe w) r p l := by
  have hw : Continuous (Function.uncurry (probe w)) := by
    unfold probe Function.uncurry
    fun_prop
  rw [show reward w K ε [] = (fun u y => K - ε * probe w u y) by
    funext u y
    simp [reward,Endpoint.Fold.word]]
  rw [scan_sub g (P := fun _ _ => K) (Q := fun u y => ε * probe w u y)
    continuous_const (continuous_const.mul hw),scan_const,scan_const_mul]

omit [Fintype I] [Fintype E] in
private theorem coeff_le (r : I → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (p : XY.Charge I) (l : List I) (z : Sample I) :
    |XY.re (p z.1) * Endpoint.Fold.word (first r z) l| ≤ 1 := by
  have h (a : Circle) : |XY.re a| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  induction l with
  | nil => simpa only [Endpoint.Fold.word,List.map_nil,List.prod_nil,mul_one] using h (p z.1)
  | cons a l ih =>
    have ha : |first r z a| ≤ 1 := by
      rw [first,abs_mul,abs_of_nonneg (h₀ a)]
      exact (mul_le_of_le_one_right (h₀ a) (h _)).trans (h₁ a)
    change |XY.re (p z.1) * (first r z a * Endpoint.Fold.word (first r z) l)| ≤ _
    rw [mul_left_comm,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ih

attribute [local fun_prop] XY.continuous_re XY.continuous_im

theorem scan_bounded (hP : Continuous (Function.uncurry P)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 →
      ∀ p l, |scan g P r p l| ≤ C := by
  let K : Set ((I → ℝ) × Sample I) := Set.Icc 0 1 ×ˢ Set.univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hz : Continuous (fun z : (I → ℝ) × Sample I =>
      (z.2.1,first z.1 z.2,second z.1 z.2)) := by
    unfold first second
    fun_prop
  have hc := ((cost_cont g 1 0).comp hz).mul (hP.comp (hz.fst.prodMk hz.snd.snd))
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc.abs.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun r h₀ h₁ p l => ?_⟩
  rw [scan,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := max M 0) ?_).trans_eq (by simp)
  filter_upwards with z
  have hm : (r,z) ∈ K := ⟨⟨h₀,h₁⟩,Set.mem_univ _⟩
  have hb := hM (Set.mem_image_of_mem _ hm)
  rw [Real.norm_eq_abs,Endpoint.Fold.Step.insert,mul_assoc (_ * _) _ (P _ _),abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coeff_le r h₀ h₁ p l z)).trans
    (hb.trans (le_max_left _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
