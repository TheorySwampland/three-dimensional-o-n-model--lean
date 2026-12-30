module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Flux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The flux of a conserved field through a plane, read with any time profile
of mass one, agrees with the flux at time zero up to the heat between the
field and the operator. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

/-- The primitive of a function of the time. -/
private def prim (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in Iic t, f u

section
variable {f : ℝ → ℝ} {c : ℝ}

private theorem prim_deriv (hf : Continuous f) (hi : Integrable f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t := by
  have he : prim f = fun t => prim f 0 + ∫ u in (0:ℝ)..t, f u := by
    funext t
    have := intervalIntegral.integral_Iic_sub_Iic hi.integrableOn (hi.integrableOn (s := Iic t))
      (a := (0:ℝ)) (b := t)
    rw [← this]
    simp only [prim,add_sub_cancel]
  rw [he]
  exact (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

private theorem prim_smooth (hf : ContDiff ℝ ∞ f) (hi : Integrable f) : ContDiff ℝ ∞ (prim f) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (prim_deriv hf.continuous hi t).differentiableAt,?_⟩
  rw [funext fun t => (prim_deriv hf.continuous hi t).deriv]
  exact hf

private theorem prim_zero (h₀ : ∫ u, f u = 0) (hz : ∀ t, c ≤ |t| → f t = 0) {t : ℝ} (h : c ≤ |t|) :
    prim f t = 0 := by
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht] at h
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => hz u (by
      have hu' : u ≤ t := hu
      rw [abs_of_nonpos (hu'.trans ht)]
      linarith)
  · rw [abs_of_nonneg ht] at h
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hz u (by
      have hu' : t < u := not_le.mp hu
      rw [abs_of_pos (ht.trans_lt hu')]
      linarith)).trans h₀

private theorem prim_bound (hi : Integrable f) (t : ℝ) : |prim f t| ≤ ∫ u, |f u| := by
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral hi.abs (.of_forall fun u => abs_nonneg _)
end

private theorem gradient_prod {P f : ℝ → ℝ} {q : ℂ → ℝ} (hP : ContDiff ℝ ∞ P) (hq : ContDiff ℝ ∞ q)
    (cP : HasCompactSupport P) (cq : HasCompactSupport q) (hd : ∀ t, HasDerivAt P (f t) t)
    (k : Fin 3) (p : ℝ × ℂ) : (gradient (.prod P q hP hq cP cq) k).toFun p =
      P p.1 * fderiv ℝ q p.2 (arrow k).2 + f p.1 * (arrow k).1 * q p.2 := by
  have h₁ : HasFDerivAt (fun p : ℝ × ℂ => P p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (f p.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) p :=
    (hd p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun p : ℝ × ℂ => q p.2)
      ((fderiv ℝ q p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hq.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h₃ : HasFDerivAt (fun p : ℝ × ℂ => P p.1 * q p.2) _ p := h₁.mul h₂
  change fderiv ℝ (fun p : ℝ × ℂ => P p.1 * q p.2) p (arrow k) = _
  rw [h₃.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {X : H →L[ℂ] H} {a r q : ℝ}

/-- The cut-off with time profile G at radius q. -/
@[expose] def shutter (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (cG : HasCompactSupport G) (q : ℝ) (hq : 0 < q) :
    Fin 3 → Test :=
  ![.prod G (plateAt q) hG (plateAt_smooth q) cG (plateAt_compact hq),0,0]

variable (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))

private theorem zero_grad (hd : g.Conserved hR hT) (φ : Test) {s : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (X : H →L[ℂ] H) (Ω : H) :
    ∫ p, ∑ k, (gradient φ k).toFun p • twist g X Ω a s k p = 0 := by
  rw [← twist_smeared g hR hT]
  have h₁ := (g.heated hR hT).left (gradient φ) hs hs ha
  have h₂ := (g.heated hR hT).right (gradient φ) hs hs zero_le_one
  rw [hd φ s hs] at h₁ h₂
  rw [← h₁,add_comm s 1,← h₂]
  simp

/-- Two time profiles of mass one read the same flux up to the heat s. -/
theorem shutter_compare (hd : g.Conserved hR hT) (hg : g.Local net) (hO : Regions R net Ω A B)
    (hΩ : heat 1 Ω = Ω) (hr : 0 < r) (hrq : r ≤ q) (hX : X ∈ A r) (ha : 0 < a) (M : ℝ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ s ∈ Ioc (0:ℝ) δ, ∀ (G G' : ℝ → ℝ) (hG : ContDiff ℝ ∞ G)
      (hG' : ContDiff ℝ ∞ G') (cG : HasCompactSupport G) (cG' : HasCompactSupport G'),
      (∀ t, q/4 ≤ |t| → G t = 0) → (∀ t, q/4 ≤ |t| → G' t = 0) → ∫ t, G t = 1 → ∫ t, G' t = 1 →
      ∫ t, |G t| ≤ M → ∫ t, |G' t| ≤ M →
      ‖(∫ p, ∑ k, (shutter G hG cG q (hr.trans_le hrq) k).toFun p • twist g X Ω a s k p) -
        ∫ p, ∑ k, (shutter G' hG' cG' q (hr.trans_le hrq) k).toFun p • twist g X Ω a s k p‖ ≤ C * s := by
  have hq := hr.trans_le hrq
  let L := min 1 (min q a)
  have hL : 0 < L := lt_min one_pos (lt_min hq ha)
  have hL₁ : L ≤ 1 := min_le_left _ _
  have hLq : L ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hLa : L ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  choose C hC hb using fun k => twist_far g hR hg hT hΩ k hL hL₁
  obtain ⟨F,hF⟩ := ((plateAt_compact hq).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((plateAt_smooth q).continuous_fderiv (by simp))
  have hF₀ : 0 ≤ F := (norm_nonneg _).trans (hF 0)
  let Z := Metric.closedBall (0:ℝ) (q/4) ×ˢ Metric.closedBall (0:ℂ) (5*q)
  let N := ∑ k, |2*M| * F * (C k * ‖X‖ * ‖Ω‖)
  have hN : 0 ≤ N := Finset.sum_nonneg fun k _ => by have := hC k; positivity
  refine ⟨N * volume.real Z,L,by positivity,hL,fun s hs G G' hG hG' cG cG' zG zG' mG mG' bG bG' => ?_⟩
  have iG : Integrable G := hG.continuous.integrable_of_hasCompactSupport cG
  have iG' : Integrable G' := hG'.continuous.integrable_of_hasCompactSupport cG'
  let f := fun t => G t - G' t
  have hf : ContDiff ℝ ∞ f := hG.sub hG'
  have hfi : Integrable f := iG.sub iG'
  have h₀ : ∫ t, f t = 0 := by rw [integral_sub iG iG',mG,mG',sub_self]
  have zf (t : ℝ) (ht : q/4 ≤ |t|) : f t = 0 := by change G t - G' t = 0; rw [zG t ht,zG' t ht,sub_self]
  have cP : HasCompactSupport (prim f) :=
    HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (q/4)) fun t ht => prim_zero h₀ zf (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,not_le] at ht
      exact ht.le)
  have hP := prim_smooth hf hfi
  have bP (t : ℝ) : |prim f t| ≤ |2*M| := by
    refine (prim_bound hfi t).trans (le_trans ?_ (le_abs_self _))
    have h := integral_add (f := fun t => |G t|) (g := fun t => |G' t|) iG.abs iG'.abs
    refine (integral_mono hfi.abs (iG.abs.add iG'.abs) fun t => abs_sub (G t) (G' t)).trans (h.le.trans ?_)
    linarith
  let φ := Test.prod (prim f) (plateAt q) hP (plateAt_smooth q) cP (plateAt_compact hq)
  let l (k : Fin 3) (p : ℝ × ℂ) : ℝ := -(prim f p.1 * fderiv ℝ (plateAt q) p.2 (arrow k).2)
  have hsplit (k : Fin 3) (p : ℝ × ℂ) : (shutter G hG cG q hq k).toFun p -
      (shutter G' hG' cG' q hq k).toFun p = (gradient φ k).toFun p + l k p := by
    rw [gradient_prod hP (plateAt_smooth q) cP (plateAt_compact hq) (prim_deriv hf.continuous hfi)]
    fin_cases k
    · change G p.1 * plateAt q p.2 - G' p.1 * plateAt q p.2 =
        _ + (G p.1 - G' p.1) * 1 * plateAt q p.2 + -_
      ring
    · change (0:ℝ) - 0 = _ + _ * 0 * _ + -_
      ring
    · change (0:ℝ) - 0 = _ + _ * 0 * _ + -_
      ring
  have hi (h : Fin 3 → Test) : Integrable fun p => ∑ k, (h k).toFun p • twist g X Ω a s k p :=
    integrable_finsetSum _ fun k _ => ((h k).smooth.continuous.smul
      (twist_continuous g hR X Ω a s k)).integrable_of_hasCompactSupport (h k).compact.smul_right
  have he : (∫ p, ∑ k, (shutter G hG cG q hq k).toFun p • twist g X Ω a s k p) -
      (∫ p, ∑ k, (shutter G' hG' cG' q hq k).toFun p • twist g X Ω a s k p) =
      ∫ p, ∑ k, l k p • twist g X Ω a s k p := by
    have h₁ := zero_grad g hR hT hd φ hs.1 ha.le X Ω
    have h₂ := integral_sub (hi (shutter G hG cG q hq)) (hi (shutter G' hG' cG' q hq))
    have h₃ := integral_sub ((hi (shutter G hG cG q hq)).sub (hi (shutter G' hG' cG' q hq))) (hi (gradient φ))
    refine h₂.symm.trans (((sub_zero _).symm.trans (congrArg (_ - ·) h₁.symm)).trans (h₃.symm.trans ?_))
    refine integral_congr_ae (.of_forall fun p => ?_)
    change (∑ k : Fin 3, (_ : H)) - (∑ k : Fin 3, (_ : H)) - ∑ k : Fin 3, (_ : H) = ∑ k : Fin 3, (_ : H)
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul,← sub_smul,hsplit,add_sub_cancel_left]
  rw [he]
  have hpt (p : ℝ × ℂ) : ‖∑ k, l k p • twist g X Ω a s k p‖ ≤ Z.indicator (fun _ => N * s) p := by
    by_cases hp : p ∈ Z
    · rw [indicator_of_mem hp,Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_mul]
      by_cases hz : fderiv ℝ (plateAt q) p.2 (arrow k).2 = 0
      · rw [hz,abs_zero,mul_zero,zero_mul]
        have := hC k
        have := hs.1
        positivity
      have hy : 4*q ≤ ‖p.2‖ := by
        by_contra hn
        refine hz ?_
        have hn' : ‖p.2‖ < 4*q := not_le.mp hn
        have hc : plateAt q =ᶠ[𝓝 p.2] fun _ => 1 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn'] with z hz
          exact plateAt_one hq (le_of_lt hz)
        rw [hc.fderiv_eq,fderiv_fun_const]
        rfl
      have ht : |p.1| ≤ q/4 := by
        have := hp.1
        rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero] at this
      have h₁ := hb k p X (by
        obtain ⟨D,ho,hD,hm⟩ := hO.inner r hr p q hrq hy ht X hX
        exact ⟨D,ho,fun y hy => hLq.trans (hD y hy),hm⟩) a hLa s hs
      have h₂ : |fderiv ℝ (plateAt q) p.2 (arrow k).2| ≤ F := by
        refine ((fderiv ℝ (plateAt q) p.2).le_opNorm _).trans ?_
        have h₃ : ‖(arrow k).2‖ ≤ 1 := by fin_cases k <;> simp [arrow]
        exact (mul_le_mul (hF _) h₃ (norm_nonneg _) hF₀).trans_eq (mul_one F)
      calc
        _ ≤ (|2*M| * F) * (C k * s * ‖X‖ * ‖Ω‖) := by
          refine mul_le_mul (mul_le_mul (bP _) h₂ (abs_nonneg _) (abs_nonneg _)) h₁ (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hp]
      have hz (k : Fin 3) : l k p = 0 := by
        rcases not_and_or.mp hp with h | h
        · have h₁ : prim f p.1 = 0 := prim_zero h₀ zf (by
            rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,not_le] at h
            exact h.le)
          change -(prim f p.1 * _) = 0
          rw [h₁,zero_mul,neg_zero]
        · have h₁ : fderiv ℝ (plateAt q) p.2 = 0 := by
            have h₂ : 5*q < ‖p.2‖ := by
              rw [mem_closedBall_zero_iff,not_le] at h
              exact h
            have hc : plateAt q =ᶠ[𝓝 p.2] fun _ => 0 := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h₂] with z hz
              exact plateAt_zero hq (le_of_lt hz)
            rw [hc.fderiv_eq,fderiv_fun_const]
            rfl
          change -(_ * fderiv ℝ (plateAt q) p.2 _) = 0
          rw [h₁,zero_apply,mul_zero,neg_zero]
      simp [hz]
  have hZ : MeasurableSet Z := measurableSet_closedBall.prod measurableSet_closedBall
  have hZ' : volume Z ≠ ⊤ :=
    ((isCompact_closedBall (0:ℝ) (q/4)).prod (isCompact_closedBall (0:ℂ) (5*q))).measure_lt_top.ne
  refine (norm_integral_le_of_norm_le ((integrable_indicator_iff hZ).mpr (integrableOn_const hZ'))
    (.of_forall hpt)).trans_eq ?_
  rw [integral_indicator hZ,setIntegral_const,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
