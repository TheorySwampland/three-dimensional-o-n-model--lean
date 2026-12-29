module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Taylor
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integrating spacetime translations against a compact test gives the
smearing operators. Shifting the state in time differentiates the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open MeasureTheory Filter Set
open Turn (Event)
open Probe (Clock)
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : Event → E →L[ℂ] E} {C : ℂ → E →L[ℂ] E} {f : Event → ℝ}

/-- Strongly continuous contractions over spacetime, with a time clock. -/
structure Moves (U : Event → E →L[ℂ] E) (C : ℂ → E →L[ℂ] E) : Prop where
  bound : ∀ p, ‖U p‖ ≤ 1
  strong : ∀ x, Continuous fun p => U p x
  time : ∀ p (r : ℝ) x, U (p + (r,0)) x = U p (C r x)

theorem Moves.short (h : Moves U C) (p : Event) (x : E) : ‖U p x‖ ≤ ‖x‖ :=
  ((U p).le_of_opNorm_le (h.bound p) x).trans_eq (one_mul _)

theorem Moves.integrable (h : Moves U C) (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    Integrable fun p => (f p : ℂ) • U p x :=
  ((Complex.continuous_ofReal.comp hf).smul (h.strong x)).integrable_of_hasCompactSupport
    ((hc.comp_left Complex.ofReal_zero).smul_right)

open Classical in
def spread (U : Event → E →L[ℂ] E) (f : Event → ℝ) : E →L[ℂ] E :=
  if h : (∀ x, Integrable fun p => (f p : ℂ) • U p x) ∧ Integrable f ∧ ∀ p, ‖U p‖ ≤ 1 then
    LinearMap.mkContinuous
      { toFun := fun x => ∫ p, (f p : ℂ) • U p x
        map_add' := fun x y => by simp only [map_add,smul_add]; exact integral_add (h.1 x) (h.1 y)
        map_smul' := fun c x => by
          simp only [map_smul,RingHom.id_apply]
          rw [← integral_smul]
          exact integral_congr_ae (.of_forall fun p => smul_comm _ _ _) }
      (∫ p, |f p|) fun x => by
        change ‖∫ p, (f p : ℂ) • U p x‖ ≤ _
        rw [← integral_mul_const]
        refine norm_integral_le_of_norm_le (h.2.1.abs.mul_const _) (.of_forall fun p => ?_)
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (((U p).le_of_opNorm_le (h.2.2 p) x).trans_eq (one_mul _))
          (abs_nonneg _)
  else 0

theorem Moves.spread_apply (h : Moves U C) (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    spread U f x = ∫ p, (f p : ℂ) • U p x := by
  rw [spread,dite_eq_left ⟨h.integrable hf hc,hf.integrable_of_hasCompactSupport hc,h.bound⟩]
  rfl

theorem Moves.spread_bound (h : Moves U C) (hf : Continuous f) (hc : HasCompactSupport f) :
    ‖spread U f‖ ≤ ∫ p, |f p| := by
  rw [spread,dite_eq_left ⟨h.integrable hf hc,hf.integrable_of_hasCompactSupport hc,h.bound⟩]
  exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => abs_nonneg _) _

def ahead : Event := (1,0)

/-- Successive time derivatives of a test. -/
def times (f : Event → ℝ) (j : ℕ) : Event → ℝ := (Divergence.along ahead)^[j] f

theorem times_succ (f : Event → ℝ) (j : ℕ) :
    times f (j+1) = Divergence.along ahead (times f j) := Function.iterate_succ_apply' _ _ _

theorem times_smooth (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (times f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [times_succ]; exact along_smooth ih _

theorem times_compact (hc : HasCompactSupport f) (j : ℕ) : HasCompactSupport (times f j) := by
  induction j with
  | zero => exact hc
  | succ j ih => rw [times_succ]; exact along_compact ih _

theorem times_support (f : Event → ℝ) (j : ℕ) : tsupport (times f j) ⊆ tsupport f := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => rw [times_succ]; exact (along_support _ _).trans ih

private theorem shifted (h : Moves U C) (hf : Continuous f) (hc : HasCompactSupport f) (x : E)
    (r : ℝ) : spread U f (C r x) = ∫ p, (f (p - (r,0)) : ℂ) • U p x := by
  have : (volume : Measure Event).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [h.spread_apply hf hc,← integral_sub_right_eq_self (fun p => (f p : ℂ) • U p (C r x)) ((r,0) : Event)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [← h.time,sub_add_cancel]

private theorem spread_deriv (h : Moves U C) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : E) (r : ℝ) :
    HasDerivAt (fun u : ℝ => spread U f (C u x)) (-(spread U (Divergence.along ahead f) (C r x))) r := by
  let g := Divergence.along ahead f
  have hg : ContDiff ℝ ∞ g := along_smooth hf ahead
  have hgc : HasCompactSupport g := along_compact hc ahead
  simp_rw [shifted h hf.continuous hc x]
  rw [shifted h hg.continuous hgc x r,← integral_neg]
  obtain ⟨M,hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
  let e : ℝ × Event → Event := fun q => q.2 + (q.1,0)
  let K := e '' (Icc (r-1) (r+1) ×ˢ tsupport g)
  have hK : IsCompact K := (isCompact_Icc.prod hgc.isCompact).image (by unfold e; fun_prop)
  have hd (p : Event) (u : ℝ) : HasDerivAt (fun u : ℝ => (f (p - (u,0)) : ℂ) • U p x)
      (-((g (p - (u,0)) : ℂ) • U p x)) u := by
    have h₁ : HasDerivAt (fun u : ℝ => p - ((u,0) : Event)) (-ahead) u := by
      have := ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : Critical.Rotation.Plane))).const_sub p
      exact this
    have h₂ := ((hf.differentiable (by simp) (p-(u,0))).hasFDerivAt.comp_hasDerivAt u h₁).ofReal_comp
    rw [map_neg,Complex.ofReal_neg] at h₂
    have := h₂.smul_const (U p x)
    rwa [neg_smul] at this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun u p => (f (p - (u,0)) : ℂ) • U p x)
    (F' := fun u p => -((g (p - (u,0)) : ℂ) • U p x)) (bound := K.indicator fun _ => M * ‖x‖)
    (Ioo_mem_nhds (by linarith : r-1 < r) (by linarith : r < r+1))
    (.of_forall fun u => ?_) ?_ ?_ (.of_forall fun p u hu => ?_) ?_
    (.of_forall fun p u _ => hd p u)).2
  · exact ((Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_id.sub continuous_const))).smul
      (h.strong x)).aestronglyMeasurable
  · exact h.integrable (f := fun p => f (p-(r,0))) (hf.continuous.comp (continuous_id.sub continuous_const))
      (hc.comp_homeomorph (Homeomorph.subRight ((r,0) : Event))) x
  · exact ((Complex.continuous_ofReal.comp (hg.continuous.comp (continuous_id.sub continuous_const))).smul
      (h.strong x)).neg.aestronglyMeasurable
  · by_cases hp : p ∈ K
    · rw [indicator_of_mem hp,norm_neg,norm_smul,Complex.norm_real]
      exact mul_le_mul (hM _) (h.short p x) (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
    · have hz : g (p-(u,0)) = 0 := by
        by_contra hne
        exact hp ⟨(u,p-(u,0)),⟨⟨hu.1.le,hu.2.le⟩,subset_tsupport _ hne⟩,by simp [e]⟩
      rw [hz,Complex.ofReal_zero,zero_smul,neg_zero,norm_zero,indicator_of_notMem hp]
  · exact (integrable_indicator_iff hK.isClosed.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)

theorem Moves.smear (h : Moves U C) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Smear C (fun j => spread U (times f j)) (fun j => ∫ p, |times f j p|) where
  bound j := h.spread_bound (times_smooth hf j).continuous (times_compact hc j)
  shift j x r := by
    rw [times_succ]
    exact spread_deriv h (times_smooth hf j) (times_compact hc j) x r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
