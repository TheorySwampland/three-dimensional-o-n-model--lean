module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The norm of a sandwich is at most a fixed multiple of the first absolute
prediction of its reading at the wall of the box, when both planes are at
sixteen box radii. The reading may be any bounded measurable function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (upper level level_subset_upper)
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Stress.Fixed.Construction
open Recovery.Plane.Sheet.Mirror.Time (Bounded observe project project_inner project_test readLp
  readLp_ae bounded_memLp)
open Equator.Loop.Time.Light.Plane (Whole atom atom_ae atom_dense)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row hit area agree area_plane observed_hit)
open scoped Topology ComplexInnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure Config} {F : Observable} {a b s : ℕ}

private theorem part_le {c : ℝ} (hc : ∀ σ, |F σ| ≤ c) (i : ℕ) (σ : Config) : |part F i σ| ≤ c := by
  unfold part piece
  split
  · exact hc _
  · exact hc σ

/-- The chain bound passes to an arbitrary bounded function of the plane. -/
private theorem chain_measurable (hν : IsFreeBoundaryState betaChi ν) (hF : Continuous F) {M : ℝ}
    {A : Finset Site} {v : Observable} (hv : IsBoundedObservable v) (hvd : DependsOn v (A : Set Site))
    (h : ∀ g : Observable, Continuous g → DependsOn g (A : Set Site) → ∀ R : ℝ, (∀ σ, |g σ| ≤ R) →
      ∀ k : ℕ, |∫ σ, (∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ)) *
        (g σ * g (shift (lift (2*k*(a+b))) σ)) ∂ν.toMeasure| ≤ R^2 * M^k) :
    ∃ R : ℝ, ∀ k : ℕ, |∫ σ, (∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ)) *
      (v σ * v (shift (lift (2*k*(a+b))) σ)) ∂ν.toMeasure| ≤ R^2 * M^k := by
  obtain ⟨R,g,hg,hgd,hR,hlim,-⟩ := WallGate.approx ν ν hv hvd
  obtain ⟨c,hc⟩ := (IsBoundedObservable.of_continuous hF).2
  refine ⟨R,fun k => ?_⟩
  have hs := Scaling.Thermal.Bond.shift_preserves hν (lift (2*k*(a+b)))
  have hp (i : ℕ) : Continuous (part F i) := by
    unfold part piece
    split
    · exact hF.comp (Scaling.Collision.Replica.Reflect.continuous_flip 0 0)
    · exact hF
  have hcont : Continuous fun σ =>
      ∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ) :=
    continuous_finsetProd _ fun i _ => (hp i).comp (continuous_shift _)
  have ht : Tendsto (fun j => ∫ σ, (∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ)) *
      (g j σ * g j (shift (lift (2*k*(a+b))) σ)) ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, (∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ)) *
        (v σ * v (shift (lift (2*k*(a+b))) σ)) ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => c^(2*k) * (R*R))
      (fun j => (hcont.mul ((hg j).mul ((hg j).comp (continuous_shift _)))).aestronglyMeasurable)
      (integrable_const _) (fun j => .of_forall fun σ => ?_) ?_
    · rw [norm_mul,norm_mul,norm_prod]
      have hR₀ : 0 ≤ R := (abs_nonneg _).trans (hR 0 (Stress.Fixed.exterior 0))
      refine mul_le_mul ?_ (mul_le_mul (hR _ _) (hR _ _) (norm_nonneg _) hR₀) (by positivity)
        (pow_nonneg ((abs_nonneg _).trans (hc (Stress.Fixed.exterior 0))) _)
      calc
        _ ≤ ∏ _i ∈ Finset.range (2*k), c := by
          gcongr with i
          exact part_le hc i _
        _ = _ := by rw [Finset.prod_const,Finset.card_range]
    · filter_upwards [hlim,hs.quasiMeasurePreserving.ae hlim] with σ h₁ h₂
      exact (h₁.mul h₂).const_mul _
  exact le_of_tendsto' ht.abs fun j => h (g j) (hg j) (hgd j) R (hR j) k

private theorem continuous_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s a b : ℕ, 1 ≤ s → 16*s ≤ a → 16*s ≤ b → ∀ (F : Observable)
      (hF : IsBoundedObservable F), Continuous F → DependsOn F (box s : Set Site) →
      ‖sandwich hν hF a b‖ ≤ C * prediction F s := by
  obtain ⟨C,hC,hw⟩ := word_bound hν ht
  refine ⟨C,hC,fun s a b hs ha hb F hF hc hd => ?_⟩
  have hp : 0 ≤ prediction F s := by
    rw [prediction_wall hF.1]
    exact integral_nonneg fun _ => abs_nonneg _
  suffices h : ‖sandwich hν hF a b‖ ^ 2 ≤ (C * prediction F s) ^ 2 from
    (sq_le_sq₀ (norm_nonneg (sandwich hν hF a b)) (mul_nonneg hC.le hp)).mp h
  refine norm_of_powers (E := Whole ν) _ (atom_dense ν) (sq_nonneg _) ?_
  rintro _ ⟨t,r,rfl⟩
  let v : Observable := (hit r).indicator (fun _ => (1:ℝ))
  have hm : MeasurableSet (hit r) := Recovery.Plane.face_le _ (observed_hit r)
  have hvb : IsBoundedObservable v := by
    refine ⟨measurable_const.indicator hm,1,fun σ => ?_⟩
    by_cases h : σ ∈ hit r <;> simp [v,h]
  have hvd : DependsOn v (area t : Set Site) := fun σ τ he => by
    have h := agree (fun i hi => he i hi) r
    by_cases hσ : σ ∈ hit r
    · simp only [v,Set.indicator_of_mem hσ,Set.indicator_of_mem (h.mp hσ)]
    · simp only [v,Set.indicator_of_notMem hσ,Set.indicator_of_notMem (mt h.mpr hσ)]
  obtain ⟨R,hR⟩ := chain_measurable (a := a) (b := b) (M := (C * prediction F s)^2) hν hc hvb hvd
    fun g hg hgd R hR k => chain_bound hw hs ha hb hc hd (area_plane t) hg hgd hR k
  refine ⟨R,fun k => ?_⟩
  let V (σ : Config) : ℂ := v σ
  have hV : Measurable[observed 2 (level 0 0)] V := by
    refine measurable_observed (Complex.measurable_ofReal.comp hvb.1) fun σ τ he => ?_
    exact congrArg Complex.ofReal (hvd fun u hu => he u (area_plane t hu))
  have hV' : Measurable[observed 2 (upper 0 0)] V :=
    hV.mono (observed_mono (level_subset_upper 0 0)) le_rfl
  have bV : Bounded V := by
    obtain ⟨K,hK⟩ := hvb.2
    exact ⟨K,fun σ => by simpa only [V,Complex.norm_real,Real.norm_eq_abs] using hK σ⟩
  have hx : atom ν r = observe ν V (hV'.mono (observed_le 2 _) le_rfl) bV := by
    apply Subtype.ext
    refine Eq.trans ?_ (project_test ν V hV bV).symm
    refine Lp.ext ((atom_ae ν r).trans (EventuallyEq.trans (.of_eq ?_) (readLp_ae ν V hV bV).symm))
    funext σ
    by_cases h : σ ∈ hit r <;> simp [V,v,h]
  have hsa : s ≤ a := by omega
  have hsb : s ≤ b := by omega
  have hS := Plays.sandwich hν hF (hd.mono fun _ h => box_band h) hsa hsb
  have hS' := Plays.sandwich hν (flip_bounded hF) ((flip_depends hd).mono fun _ h => box_band h) hsb hsa
  have hi : ⟪atom ν r,(((sandwich hν hF a b).adjoint * sandwich hν hF a b)^k) (atom ν r)⟫ =
      ((∫ σ, (∏ i ∈ Finset.range (2*k), part F i (shift (lift (place a b i)) σ)) *
        (v σ * v (shift (lift (2*k*(a+b))) σ)) ∂ν.toMeasure : ℝ) : ℂ) := by
    have hp := power_inner (P := fun τ => (flip F τ : ℂ)) (Q := fun τ => (F τ : ℂ)) hS' hS hV
      (hV'.mono (observed_le 2 _) le_rfl) bV k
    rw [sandwich_adjoint,hx,hp]
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) integral_complex_ofReal
    have hc (i : ℕ) (τ : Config) : piece (fun τ => (flip F τ : ℂ)) (fun τ => (F τ : ℂ)) i τ =
        (part F i τ : ℂ) := by
      by_cases h : Even i <;> simp [part,piece,h]
    simp only [V,word,hc,Complex.conj_ofReal]
    push_cast
    ring
  rw [hi,Complex.norm_real]
  exact hR k

/-- A reading between two distant planes acts with norm at most a fixed
multiple of its first absolute prediction. -/
theorem sandwich_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s a b : ℕ, 1 ≤ s → 16*s ≤ a → 16*s ≤ b → ∀ (F : Observable)
      (hF : IsBoundedObservable F), DependsOn F (box s : Set Site) →
      ‖sandwich hν hF a b‖ ≤ C * prediction F s := by
  obtain ⟨C,hC,h⟩ := continuous_bound hν ht
  refine ⟨C,hC,fun s a b hs ha hb F hF hd => ?_⟩
  obtain ⟨R,g,hg,hgd,hR,hlim,hfree⟩ := WallGate.approx ν (freeCube s) hF hd
  have hgb (j : ℕ) : IsBoundedObservable (g j) := .of_continuous (hg j)
  have hp (X : Observable) (hX : Measurable X) : 0 ≤ prediction X s := by
    rw [prediction_wall hX]
    exact integral_nonneg fun _ => abs_nonneg _
  let e (j : ℕ) := ∫ σ, |(g j - F) σ| ∂(freeCube s).toMeasure
  have he : Tendsto e atTop (𝓝 0) := by
    obtain ⟨K,hK⟩ := hF.2
    have h₀ : (∫ _ : Config, (0:ℝ) ∂(freeCube s).toMeasure) = 0 := integral_zero _ _
    rw [← h₀]
    refine tendsto_integral_of_dominated_convergence (fun _ => R+K)
      (fun j => ((hg j).measurable.sub hF.1).abs.aestronglyMeasurable) (integrable_const _)
      (fun j => .of_forall fun σ => ?_) ?_
    · rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hR j σ) (hK σ))
    · filter_upwards [hfree] with σ hσ
      have := (hσ.sub_const (F σ)).abs
      rwa [sub_self,abs_zero] at this
  have hpred (j : ℕ) : prediction (g j) s ≤ prediction F s + e j := by
    have h₁ := Stress.Fixed.prediction_add_le hF ((hgb j).sub hF) s
    rw [add_sub_cancel] at h₁
    exact h₁.trans (add_le_add le_rfl (prediction_le_integral hs ((hgb j).sub hF).1
      (((hgb j).sub hF).integrable _)))
  have hw (x y : Whole ν) : ‖⟪x,sandwich hν hF a b y⟫‖ ≤ C * prediction F s * (‖x‖*‖y‖) := by
    have hs' := Scaling.Thermal.Bond.shift_preserves hν (lift (a+b))
    have hxy : Integrable (fun σ => ‖x.val σ‖ * ‖y.val (shift (lift (a+b)) σ)‖) ν.toMeasure :=
      MemLp.integrable_mul (Lp.memLp x.val).norm ((Lp.memLp y.val).comp_measurePreserving hs').norm
    have hl : Tendsto (fun j => ⟪x,sandwich hν (hgb j) a b y⟫) atTop
        (𝓝 ⟪x,sandwich hν hF a b y⟫) := by
      simp only [sandwich_inner]
      refine tendsto_integral_of_dominated_convergence
        (fun σ => R * (‖x.val σ‖ * ‖y.val (shift (lift (a+b)) σ)‖)) (fun j => ?_) (hxy.const_mul R)
        (fun j => .of_forall fun σ => ?_) ?_
      · exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x.val)).mul
          ((Complex.measurable_ofReal.comp (measurable_lift (hgb j) a)).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable y.val).comp_measurePreserving hs'))
      · rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,mul_left_comm]
        exact mul_le_mul_of_nonneg_right (hR j _) (by positivity)
      · filter_upwards [(Scaling.Thermal.Bond.shift_preserves hν (lift a)).quasiMeasurePreserving.ae hlim]
          with σ hσ
        exact (((Complex.continuous_ofReal.tendsto _).comp hσ).mul_const _).const_mul _
    have hr : Tendsto (fun j => C * (prediction F s + e j) * (‖x‖*‖y‖)) atTop
        (𝓝 (C * (prediction F s + 0) * (‖x‖*‖y‖))) := ((he.const_add _).const_mul C).mul_const _
    rw [add_zero] at hr
    refine le_of_tendsto_of_tendsto' hl.norm hr fun j => ?_
    refine (norm_inner_le_norm (𝕜 := ℂ) x (sandwich hν (hgb j) a b y)).trans ?_
    have h₁ := (sandwich hν (hgb j) a b).le_of_opNorm_le
      ((h s a b hs ha hb (g j) (hgb j) (hg j) (hgd j)).trans
        (mul_le_mul_of_nonneg_left (hpred j) hC.le)) y
    exact (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_eq (by ring)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (hp F hF.1)) fun y => ?_
  by_cases hz : ‖sandwich hν hF a b y‖ = 0
  · rw [hz]
    exact mul_nonneg (mul_nonneg hC.le (hp F hF.1)) (norm_nonneg _)
  have h₂ := hw (sandwich hν hF a b y) y
  have h₃ : ‖sandwich hν hF a b y‖ * ‖sandwich hν hF a b y‖ ≤
      ‖⟪sandwich hν hF a b y,sandwich hν hF a b y⟫‖ := by
    rw [← sq,norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact RCLike.re_le_norm _
  refine le_of_mul_le_mul_left ?_ ((norm_nonneg _).lt_of_ne' hz)
  exact (h₃.trans h₂).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
