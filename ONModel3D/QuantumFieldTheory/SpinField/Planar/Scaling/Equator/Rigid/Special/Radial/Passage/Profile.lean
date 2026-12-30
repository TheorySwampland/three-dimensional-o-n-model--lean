module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Shutter
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Shutter
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plane
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The zeroth time test reads the flux through the plane. Every positive time derivative reads only the error on the outer boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

variable {q : ℝ} {C : Fin 3 → ℝ} {f : ℝ → ℝ}

def plane (q : ℝ) (w : Current) := ∫ y, plateAt q y • w 0 (0,y)

private theorem test_ext {h g : Test} (he : h.toFun = g.toFun) : h = g := by
  cases h
  cases g
  cases he
  rfl

private theorem zero_back : (0 : Test).back = 0 := by
  apply test_ext
  change (fun p : ℝ × ℂ => -fderiv ℝ (fun _ => (0:ℝ)) p (1,0)) = fun _ => 0
  simp

private theorem backward (hq : 0 < q) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) :
    (fun k => (shutter f hf cf q hq k).back) =
    shutter (-deriv f) (contDiff_infty_iff_deriv.mp hf).2.neg cf.deriv.neg q hq := by
  funext k
  fin_cases k
  · apply test_ext
    funext p
    let φ := Test.prod f (plateAt q) hf (plateAt_smooth q) cf (plateAt_compact hq)
    change -(gradient φ 0).toFun p = -deriv f p.1 * plateAt q p.2
    rw [gradient_prod hf (plateAt_smooth q) cf (plateAt_compact hq)
      (fun t => (hf.differentiable (by simp) t).hasDerivAt)]
    simp [arrow]
  · exact zero_back
  · exact zero_back

private theorem shape (hq : 0 < q) (j : ℕ) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f),
      (∀ t, q/8 < |t| → f t = 0) ∧ profile q hq j = shutter f hf cf q hq := by
  induction j with
  | zero => exact ⟨_,pulseAt_smooth q,pulseAt_compact hq,fun _ ht => pulseAt_zero hq ht.le,rfl⟩
  | succ j ih =>
    obtain ⟨f,hf,cf,hz,he⟩ := ih
    refine ⟨_,(contDiff_infty_iff_deriv.mp hf).2.neg,cf.deriv.neg,?_,?_⟩
    · intro t ht
      have h : f =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with u hu
        exact hz u hu
      rw [h.deriv_eq,deriv_const,neg_zero]
    · rw [profile,he,backward]
      rfl

private theorem test_shutter (hq : 0 < q) (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (w : Current) : test (shutter f hf cf q hq) w = through q f w := by
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (∑ k, ((shutter f hf cf q hq k).toFun p : ℂ) * w k p) = _
  rw [Fin.sum_univ_three]
  change _ + ((0:ℝ):ℂ) * _ + ((0:ℝ):ℂ) * _ = _
  rw [Complex.ofReal_zero,zero_mul,zero_mul,add_zero,add_zero]
  exact Complex.coe_smul _ _

private theorem baseline (hq : 0 < q) (hC : ∀ k, 0 ≤ C k) :
    ∃ K ≥ (0:ℝ), ∀ w : Current, (∀ k, Continuous (w k)) → (∀ φ, test (gradient φ) w = 0) →
      ∀ δ ≥ 0, Far C q δ w → ‖through q (pulseAt q) w - plane q w‖ ≤ K * δ := by
  obtain ⟨K,hK,h⟩ := edge hq hC zero_le_two
  refine ⟨K,hK,fun w hw hg δ hδ hfar => ?_⟩
  have ht := (narrow (hw 0) hq).const_sub (through q (pulseAt q) w)
  refine le_of_tendsto ht.norm ?_
  filter_upwards [Ioo_mem_nhdsGT hq] with e he
  let f := fun t => pulseAt q t - pulseAt e t
  have hf : ContDiff ℝ ∞ f := (pulseAt_smooth q).sub (pulseAt_smooth e)
  have cf : HasCompactSupport f := (pulseAt_compact hq).sub (pulseAt_compact he.1)
  have hi (r) (hr : 0 < r) : Integrable (pulseAt r) :=
    (pulseAt_smooth r).continuous.integrable_of_hasCompactSupport (pulseAt_compact hr)
  have hfi : Integrable f := (hi q hq).sub (hi e he.1)
  have hm : ∫ t, f t = 0 := by
    unfold f
    rw [integral_sub (hi q hq) (hi e he.1),pulseAt_mass hq,pulseAt_mass he.1,sub_self]
  have hz (t) (ht : q/4 ≤ |t|) : f t = 0 := by
    unfold f
    rw [pulseAt_zero hq (by linarith),pulseAt_zero he.1 (by linarith [he.2]),sub_self]
  have hb (t) : |prim f t| ≤ 2 := by
    refine (prim_bound hfi t).trans ?_
    refine (integral_mono hfi.abs ((hi q hq).abs.add (hi e he.1).abs) fun u => abs_sub _ _).trans ?_
    change (∫ t, |pulseAt q t| + |pulseAt e t|) ≤ 2
    rw [integral_add (hi q hq).abs (hi e he.1).abs,pulseAt_abs hq,pulseAt_abs he.1,one_add_one_eq_two]
  have hz' (t) (ht : q/4 ≤ |t|) := prim_zero hm hz ht
  have cp : HasCompactSupport (prim f) :=
    HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (q/4)) fun t ht => hz' _ (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,not_le] at ht
      exact ht.le)
  have hl := h _ f (prim_smooth hf hfi) hf cp cf (prim_deriv hf.continuous hfi) hb hz'
    w hw hg δ hδ hfar
  change ‖through q (pulseAt q) w - through q (pulseAt e) w‖ ≤ _
  unfold through at hl ⊢
  rw [← integral_sub (continuous_through hq (pulseAt_smooth q) (pulseAt_compact hq) hw)
    (continuous_through hq (pulseAt_smooth e) (pulseAt_compact he.1) hw)]
  simpa only [f,sub_mul,sub_smul] using hl

theorem profile_bound (hq : 0 < q) (hC : ∀ k, 0 ≤ C k) (j : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ w : Current, (∀ k, Continuous (w k)) → (∀ φ, test (gradient φ) w = 0) →
      ∀ δ ≥ 0, Far C q δ w →
        ‖test (profile q hq j) w - (if j = 0 then plane q w else 0)‖ ≤ K * δ := by
  cases j with
  | zero =>
    obtain ⟨K,hK,h⟩ := baseline hq hC
    refine ⟨K,hK,fun w hw hg δ hδ hfar => ?_⟩
    rw [ite_eq_left rfl,show profile q hq 0 = shutter (pulseAt q) (pulseAt_smooth q)
      (pulseAt_compact hq) q hq from rfl,test_shutter]
    exact h w hw hg δ hδ hfar
  | succ j =>
    obtain ⟨f,hf,cf,hz,he⟩ := shape hq j
    obtain ⟨M,hM⟩ := cf.neg.exists_bound_of_continuous hf.neg.continuous
    obtain ⟨K,hK,h⟩ := edge hq hC ((norm_nonneg _).trans (hM 0))
    refine ⟨K,hK,fun w hw hg δ hδ hfar => ?_⟩
    rw [ite_eq_right (Nat.succ_ne_zero _),sub_zero,profile,he,backward,test_shutter]
    exact h _ _ hf.neg (contDiff_infty_iff_deriv.mp hf).2.neg cf.neg cf.deriv.neg
      (fun t => (hf.differentiable (by simp) t).hasDerivAt.neg)
      (fun t => (Real.norm_eq_abs _).symm.le.trans (hM t))
      (fun t ht => by rw [hz t (by linarith),neg_zero]) w hw hg δ hδ hfar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
