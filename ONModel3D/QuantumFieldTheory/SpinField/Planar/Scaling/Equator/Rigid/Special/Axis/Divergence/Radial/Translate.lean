module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Side
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Abel

/-! Translations in real time and in the plane. A test derivative may be moved
to a vector which is differentiable along the translations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event)
open Probe (Clock)
open Local (cool cool_add cool_bound Moves spread)
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E}

/-- The translation by an event. -/
@[expose] def translate (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) (p : Event) : E →L[ℂ] E :=
  C (p.1:ℂ) * V p.2

theorem translate_add (h : Clock C Ω) (hV : Shifts C V) (p q : Event) :
    translate C V (p+q) = translate C V p * translate C V q := by
  have hc : Commute (V p.2) (C (q.1:ℂ)) := hV.clock _ (by simp)
  simp only [translate,Prod.fst_add,Prod.snd_add,Complex.ofReal_add]
  rw [h.add (by simp) (by simp),hV.add,mul_assoc,mul_assoc,← mul_assoc (V p.2),hc.eq,mul_assoc]

theorem translate_bound (h : Clock C Ω) (hV : Shifts C V) (p : Event) (x : E) :
    ‖translate C V p x‖ ≤ ‖x‖ := by
  change ‖C (p.1:ℂ) (V p.2 x)‖ ≤ _
  refine (((C (p.1:ℂ)).le_of_opNorm_le (h.bound (by simp)) _).trans_eq (one_mul _)).trans_eq ?_
  exact hV.norm_le p.2 x

private theorem joint (h : Clock C Ω) {X : Type*} [TopologicalSpace X] {u : X → ℝ} {f : X → E}
    (hu : Continuous u) (hf : Continuous f) : Continuous fun p => C (u p:ℂ) (f p) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h₁ : Tendsto (fun q => ‖f q - f p‖) (𝓝 p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto p)
  have hc : Continuous fun q => C (u q:ℂ) (f p) :=
    (h.strong (f p)).comp_continuous (Complex.continuous_ofReal.comp hu) fun q => by simp
  have h₂ := (tendsto_iff_norm_sub_tendsto_zero.mp (hc.tendsto p)).const_add 0 |>.add h₁
  rw [zero_add,zero_add] at h₂
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) h₂
  have he : C (u q:ℂ) (f q) - C (u p:ℂ) (f p) =
      (C (u q:ℂ) (f p) - C (u p:ℂ) (f p)) + C (u q:ℂ) (f q - f p) := by rw [map_sub]; abel
  rw [he,zero_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (((C (u q:ℂ)).le_of_opNorm_le (h.bound (by simp)) _).trans_eq (one_mul _)))

theorem translate_continuous (h : Clock C Ω) (hV : Shifts C V) (x : E) :
    Continuous fun p => translate C V p x := by
  have hsmooth (d : ℝ) (hd : 0 < d) : Continuous fun p => translate C V p (cool C d x) := by
    have hd' : 0 < d/2 := half_pos hd
    let F (y : Plane) := (V (EuclideanSpace.single 0 (y 0)) * cool C (d/2))
      ((V (EuclideanSpace.single 1 (y 1)) * cool C (d/2)) x)
    have hF : Continuous F := by
      have c₀ := (hV.smooth 0 (d/2) hd').continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
      have c₁ := (hV.smooth 1 (d/2) hd').continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
      exact c₀.clm_apply (c₁.clm_apply continuous_const)
    have hy (y : Plane) : V y (cool C d x) = F y := by
      have e₁ : y = EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1) := by
        ext i
        fin_cases i <;> simp
      have hc : Commute (V (EuclideanSpace.single 1 (y 1))) (cool C (d/2)) := hV.clock _ (by simpa using hd'.le)
      have e₂ : V y * cool C d = (V (EuclideanSpace.single 0 (y 0)) * cool C (d/2)) *
          (V (EuclideanSpace.single 1 (y 1)) * cool C (d/2)) := by
        conv_lhs => rw [e₁,hV.add,← add_halves d,cool_add h hd'.le hd'.le]
        simp only [mul_assoc]
        rw [← mul_assoc (V (EuclideanSpace.single 1 (y 1))),hc.eq,mul_assoc,hc.eq]
      exact DFunLike.congr_fun e₂ x
    have he : (fun p => translate C V p (cool C d x)) = fun p : Event => C (p.1:ℂ) (F p.2) :=
      funext fun p => congrArg (C (p.1:ℂ)) (hy p.2)
    rw [he]
    exact joint h continuous_fst (hF.comp continuous_snd)
  have hlim : Tendsto (fun d : ℝ => cool C d x) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousOn (fun d : ℝ => cool C d x) (Ici 0) :=
      (h.strong x).comp (by fun_prop) fun d hd => by simpa using hd
    have h₁ := (hc 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have h₀ : cool C 0 x = x := by simp [cool,h.zero]
    rwa [h₀] at h₁
  have hu : TendstoUniformly (fun (d : ℝ) p => translate C V p (cool C d x)) (fun p => translate C V p x) (𝓝[>] 0) := by
    refine Metric.tendstoUniformly_iff.mpr fun e he => ?_
    filter_upwards [Metric.tendsto_nhds.mp hlim e he] with d hd p
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact (translate_bound h hV p _).trans_lt (by rwa [← dist_eq_norm])
  exact hu.continuous ((eventually_mem_nhdsWithin.mono fun d hd => hsmooth d hd).frequently)

theorem translate_moves (h : Clock C Ω) (hV : Shifts C V) : Moves (translate C V) C where
  bound p := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact translate_bound h hV p x
  strong := translate_continuous h hV
  time p r x := by
    rw [translate_add h hV]
    have h₀ : translate C V (r,0) = C (r:ℂ) := by simp only [translate,hV.zero,mul_one]
    rw [h₀]
    rfl

/-- Integration by parts along an event. -/
theorem spread_parts (h : Clock C Ω) (hV : Shifts C V) {φ : Event → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (e : Event) {x y : E}
    (hd : HasDerivAt (fun r : ℝ => translate C V (r • e) x) y 0) :
    spread (translate C V) (Divergence.along e φ) x = -spread (translate C V) φ y := by
  have hm := translate_moves h hV
  have hs : ContDiff ℝ ∞ (Divergence.along e φ) := along_smooth hφ e
  have hsc : HasCompactSupport (Divergence.along e φ) := along_compact hc e
  rw [hm.spread_apply hs.continuous hsc,hm.spread_apply hφ.continuous hc]
  have hline (p : Event) : HasLineDerivAt ℝ (fun p => translate C V p x) (translate C V p y) p e := by
    have h₁ := ((translate C V p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    refine h₁.congr_of_eventuallyEq (.of_forall fun r => ?_)
    change translate C V (p + r • e) x = _
    rw [translate_add h hV]
    rfl
  have hint {f : Event → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (u : E) :
      Integrable fun p => f p • translate C V p u :=
    (hf.smul (hm.strong u)).integrable_of_hasCompactSupport (hfc.smul_right)
  have : (volume : Measure Event).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure Plane)).IsAddHaarMeasure
  have hp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Event)) (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := φ)
    (f' := Divergence.along e φ) (g := fun p => translate C V p x) (g' := fun p => translate C V p y) (v := e)
    (hint hs.continuous hsc x) (hint hφ.continuous hc y) (hint hφ.continuous hc x)
    (fun p _ => ((hφ.differentiable (by simp)) p).hasFDerivAt.hasLineDerivAt e) (fun p _ => hline p)
  simp only [ContinuousLinearMap.lsmul_apply] at hp
  simp only [Complex.coe_smul]
  rw [hp,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
