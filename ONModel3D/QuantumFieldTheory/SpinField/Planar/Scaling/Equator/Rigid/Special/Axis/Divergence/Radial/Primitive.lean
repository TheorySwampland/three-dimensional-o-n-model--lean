module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Side
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A closed one-form of orbits has a primitive orbit. The primitive is the
time integral of the time component, and closedness gives its plane
derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open Set Filter MeasureTheory
open Probe (Clock)
open Local (cool cool_add cool_bound)
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E} {f g : ℝ × Plane → E}
    {w : Fin 3 → ℝ × Plane → E}

/-- A closed one-form whose components are decaying orbits. -/
structure Form (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) (w : Fin 3 → ℝ × Plane → E) : Prop where
  orbit : ∀ j, Orbit C V (w j)
  closed : ∀ (i : Fin 2), ∀ q ∈ upper, ∃ v,
    HasDerivAt (fun r : ℝ => w i.succ (q.1+r,q.2)) v 0 ∧
    HasDerivAt (fun r : ℝ => w 0 (q.1,q.2+EuclideanSpace.single i r)) v 0
  decay : ∃ A : ℝ, ∀ j, ∀ s : ℝ, 1 ≤ s → ‖w j (s,0)‖ ≤ A/s^2

def primitive (w : Fin 3 → ℝ × Plane → E) (q : ℝ × Plane) : E := -∫ r in Ioi (0:ℝ), w 0 (q.1+r,q.2)

theorem Shifts.norm_le (hV : Shifts C V) (y : Plane) (x : E) : ‖V y x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),hV.inner,← mul_apply_eq_comp,← hV.add,neg_add_cancel,hV.zero,
    norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  rfl

theorem Orbit.norm_shift (hf : Orbit C V f) (h : Clock C Ω) (hV : Shifts C V) {q : ℝ × Plane}
    (hq : q ∈ upper) : ‖f q‖ = ‖f (q.1,0)‖ := by
  have hm := hf.moves (q.1,0) hq 0 le_rfl q.2
  rw [add_zero,zero_add] at hm
  have h₀ : cool C 0 = 1 := by simp [cool,h.zero]
  rw [show f q = f (q.1,q.2) from rfl,hm,h₀,hV.norm_le]
  rfl

private theorem envelope (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (j : Fin 3)
    {q : ℝ × Plane} (hq : q ∈ upper) :
    ∃ B : ℝ, ∀ r : ℝ, 0 ≤ r → ‖w j (q.1+r,q.2)‖ ≤ B*(1+r^2)⁻¹ := by
  have hq' : 0 < q.1 := hq
  obtain ⟨A,hA⟩ := hw.decay
  refine ⟨2*max A ‖w j (q.1,0)‖,fun r hr => ?_⟩
  have hs : (q.1+r,q.2) ∈ upper := add_pos_of_pos_of_nonneg hq' hr
  rw [(hw.orbit j).norm_shift h hV hs,mul_assoc,← div_eq_mul_inv]
  have hM : 0 ≤ max A ‖w j (q.1,0)‖ := (norm_nonneg _).trans (le_max_right _ _)
  rcases le_total r 1 with hr' | hr'
  · refine ((hw.orbit j).norm_anti h hV hq' (le_add_of_nonneg_right hr)).trans
      ((le_max_right A _).trans ?_)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hr₂ : r^2 ≤ 1 := pow_le_one₀ hr hr'
    nlinarith only [hM,hr₂]
  · have hA' : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA j 1 le_rfl)
    refine (hA j _ (hr'.trans (le_add_of_nonneg_left hq'.le))).trans ?_
    have h₁ : A/(q.1+r)^2 ≤ max A ‖w j (q.1,0)‖/r^2 :=
      div_le_div₀ hM (le_max_left _ _) (by positivity)
        (pow_le_pow_left₀ hr (le_add_of_nonneg_left hq'.le) 2)
    refine h₁.trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hM,hr',mul_nonneg hM (sub_nonneg.mpr (one_le_pow₀ (n := 2) hr'))]

private theorem component (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (j : Fin 3)
    {q : ℝ × Plane} (hq : q ∈ upper) : IntegrableOn (fun r : ℝ => w j (q.1+r,q.2)) (Ioi 0) := by
  obtain ⟨B,hB⟩ := envelope hw h hV j hq
  refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul B).integrableOn) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((hw.orbit j).smooth h hV).continuousOn.comp (by fun_prop)
      fun r hr => add_pos (show 0 < q.1 from hq) hr
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr => hB r (le_of_lt hr)

theorem Form.primitive_orbit (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) :
    Orbit C V (primitive w) := by
  constructor
  intro q hq s hs y
  have hi := component hw h hV 0 hq
  rw [primitive,primitive,map_neg,map_neg,← ContinuousLinearMap.integral_comp_comm _ hi,
    ← ContinuousLinearMap.integral_comp_comm _ ((cool C s).integrable_comp hi)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hm := (hw.orbit 0).moves (q.1+r,q.2) (add_pos (show 0 < q.1 from hq) hr) s hs y
  dsimp only at hm ⊢
  rw [← hm,add_right_comm]

omit [CompleteSpace E] in
private theorem time_eq (q : ℝ × Plane) (s : ℝ) :
    primitive w (s,q.2) = -∫ r in Ioi s, w 0 (r,q.2) := by
  rw [primitive]
  congr 1
  have hm := (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (measurableEmbedding_addLeft s) (fun r : ℝ => w 0 (r,q.2)) (Ioi s)
  rwa [show (fun r : ℝ => s+r) ⁻¹' Ioi s = Ioi 0 by ext r; simp] at hm

private theorem shifted (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (y : Plane) {s : ℝ}
    (hs : 0 < s) : IntegrableOn (fun r : ℝ => w 0 (r,y)) (Ioi s) := by
  have hm := (measurePreserving_add_left volume s).integrableOn_comp_preimage
    (measurableEmbedding_addLeft s) (f := fun r : ℝ => w 0 (r,y)) (s := Ioi s)
  rw [show (fun r : ℝ => s+r) ⁻¹' Ioi s = Ioi 0 by ext r; simp] at hm
  exact hm.mp (component hw h hV 0 (q := (s,y)) hs)

theorem Form.primitive_time (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) {q : ℝ × Plane}
    (hq : q ∈ upper) : HasDerivAt (fun r : ℝ => primitive w (q.1+r,q.2)) (w 0 q) 0 := by
  have hq' : 0 < q.1 := hq
  let c := q.1/2
  have hc : 0 < c := by unfold c; positivity
  have hu : ContinuousOn (fun r : ℝ => w 0 (r,q.2)) (Ioi 0) :=
    ((hw.orbit 0).smooth h hV).continuousOn.comp (by fun_prop) fun r hr => hr
  have hd : HasDerivAt (fun s : ℝ => ∫ r in c..s, w 0 (r,q.2)) (w 0 (q.1,q.2)) q.1 := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hu.continuousAt (Ioi_mem_nhds hq'))
    · refine (hu.mono fun r hr => ?_).intervalIntegrable
      exact (lt_min hc hq').trans_le hr.1
    · exact hu.stronglyMeasurableAtFilter isOpen_Ioi _ hq'
  have hd' : HasDerivAt (fun s : ℝ => primitive w (s,q.2)) (w 0 q) q.1 := by
    refine (hd.sub_const (∫ r in Ioi c, w 0 (r,q.2))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hq'] with s hs
    rw [time_eq q s,← intervalIntegral.integral_interval_add_Ioi (shifted hw h hV q.2 hc)
      (shifted hw h hV q.2 hs)]
    abel
  exact HasDerivAt.comp_const_add (f := fun s : ℝ => primitive w (s,q.2)) q.1 0 (by rwa [add_zero])

theorem Form.primitive_vanish (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) :
    Tendsto (fun s : ℝ => primitive w (s,0)) atTop (𝓝 0) := by
  have ht := tendsto_setIntegral_of_antitone (μ := volume) (f := fun r : ℝ => w 0 (r,(0:Plane)))
    (s := fun s : ℝ => Ioi s) (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨1,shifted hw h hV 0 one_pos⟩
  have he : ⋂ s : ℝ, Ioi s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => lt_irrefl x (mem_iInter.mp hx x)
  rw [he,setIntegral_empty] at ht
  simpa only [neg_zero,time_eq ((0:ℝ),(0:Plane))] using! ht.neg

omit [CompleteSpace E] in
private theorem decay_zero (hw : Form C V w) (j : Fin 3) :
    Tendsto (fun s : ℝ => w j (s,0)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hw.decay
  have ht : Tendsto (fun s : ℝ => A/s^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun s hs => hA j s hs) ht

private theorem side_axis (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (i : Fin 2) {d : ℝ}
    (hd : 0 < d) {s : ℝ} (hs : d < s) : slope C V i d (primitive w (s-d,0)) = w i.succ (s,0) := by
  let T : E →L[ℝ] E := (slope C V i d).restrictScalars ℝ
  let u (s : ℝ) := T (primitive w (s-d,0)) - w i.succ (s,0)
  have hu (r : ℝ) (hr : d < r) : HasDerivAt u 0 r := by
    have h₁ : HasDerivAt (fun s : ℝ => primitive w (s-d,0)) (w 0 (r-d,0)) r :=
      HasDerivAt.comp_sub_const (f := fun s : ℝ => primitive w (s,0)) r d
        (slide (hw.primitive_time h hV (q := (r-d,0)) (sub_pos.mpr hr)))
    obtain ⟨v,hv,hv'⟩ := hw.closed i (r,0) (hd.trans hr)
    have h₂ := (hw.orbit 0).side hV i hd (q := (r,0)) hr
    have he : v = T (w 0 (r-d,0)) := by
      rw [hv'.unique h₂]
      change V 0 _ = _
      rw [hV.zero]
      rfl
    have h₃ := (T.hasFDerivAt.comp_hasDerivAt r h₁).sub (slide (u := fun s : ℝ => w i.succ (s,0)) hv)
    rwa [he,sub_self] at h₃
  have hc (t : ℝ) (ht : s ≤ t) : u t = u s :=
    constant_of_has_deriv_right_zero (fun r hr => (hu r (hs.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hu r (hs.trans_le hr.1)).hasDerivWithinAt) t ⟨ht,le_rfl⟩
  have hl : Tendsto u atTop (𝓝 0) := by
    have h₁ : Tendsto (fun s : ℝ => primitive w (s-d,0)) atTop (𝓝 0) :=
      (hw.primitive_vanish h hV).comp (tendsto_atTop_add_const_right atTop (-d) tendsto_id)
    simpa using ((T.continuous.tendsto 0).comp h₁).sub (decay_zero hw i.succ)
  have hz : u s = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_ge_atTop s).mono fun t ht => (hc t ht).symm)) hl
  exact sub_eq_zero.mp hz

theorem Form.primitive_side (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V) (i : Fin 2)
    {q : ℝ × Plane} (hq : q ∈ upper) :
    HasDerivAt (fun r : ℝ => primitive w (q.1,q.2+EuclideanSpace.single i r)) (w i.succ q) 0 := by
  have hq' : 0 < q.1 := hq
  have hs := (hw.primitive_orbit h hV).side hV i (d := q.1/2) (half_pos hq') (q := q)
    (half_lt_self hq')
  rw [side_axis hw h hV i (half_pos hq') (half_lt_self hq')] at hs
  have hm := (hw.orbit i.succ).moves (q.1,0) hq 0 le_rfl q.2
  rw [add_zero,zero_add,show cool C 0 = 1 by simp [cool,h.zero]] at hm
  rwa [← show w i.succ q = V q.2 (w i.succ (q.1,0)) from hm] at hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
