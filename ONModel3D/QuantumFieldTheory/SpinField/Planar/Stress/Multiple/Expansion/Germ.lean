module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Prim
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compact

/-! Moving the common center of a radial insertion. Derivatives of any
order converge strongly because a translation after a fixed contraction
extends to a bounded operator on the Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

structure RadialFamily (G : ScalarStressKernel 2 (Fin 2)) (Δ a R : ℝ)
    (u : ℝ → Point 2 → Space G Δ) : Prop where
  positive : 0 < R
  smooth : ∀ r, 0 < r → r < R → ContDiffAt ℝ ∞ (u r) 0
  scale : ∀ r t, 0 < r → r < R → UnitRadius t →
    (fun x => u (t * r) (t • x)) =ᶠ[𝓝 0] (fun x => t ^ (-a) • flow G Δ t (u r x))
  velocity : ∀ r t, 0 < r → r < R → (ht : Regular t) → ∀ i : Fin 3,
    (fun x => fderiv ℝ (u (t * r)) (t • x) (axis i)) =ᶠ[𝓝 0]
      (fun x => t ^ (-a) • raised G Δ ht.radius i (u r x))
  limit : ∃ v, Tendsto (fun r => u r 0) (𝓝[>] 0) (𝓝 v)

namespace RadialFamily

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ a R r t : ℝ}
    {u : ℝ → Point 2 → Space G Δ}

private theorem within (hr : 0 < r) (hr' : r < R) (ht : UnitRadius t) : t * r < R :=
  (mul_le_of_le_one_left hr.le ht.2).trans_lt hr'

theorem jet_scale (h : RadialFamily G Δ a R u) (I : List (Fin 3))
    (hr : 0 < r) (hr' : r < R) (ht : UnitRadius t) :
    jet I (u (t * r)) 0 = t ^ (-(a + I.length)) • flow G Δ t (jet I (u r) 0) := by
  simpa only [smul_zero] using (scale_jet _ ht.1 (h.smooth _ hr hr')
    (h.smooth _ (mul_pos ht.1 hr) (within hr hr' ht)) (h.scale _ _ hr hr' ht) I).eq_of_nhds

theorem jet_raise (h : RadialFamily G Δ a R u) (I : List (Fin 3)) (i : Fin 3)
    (hr : 0 < r) (hr' : r < R) (ht : Regular t) :
    jet (I ++ [i]) (u (t * r)) 0 =
      t ^ (-(a + I.length)) • raised G Δ ht.radius i (jet I (u r) 0) := by
  rw [jet_snoc]
  simpa only [smul_zero, jet_cons, jet_nil] using
    (scale_jet _ ht.radius.1 (h.smooth _ hr hr')
      (jet_smooth [i] (h.smooth _ (mul_pos ht.radius.1 hr) (within hr hr' ht.radius)))
      (h.velocity _ _ hr hr' ht i) I).eq_of_nhds

theorem jet_limit (h : RadialFamily G Δ a R u) (I : List (Fin 3)) :
    ∃ v, Tendsto (fun r => jet I (u r) 0) (𝓝[>] 0) (𝓝 v) := by
  induction I using List.reverseRecOn with
  | nil => exact h.limit
  | append_singleton I i ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨t,ht⟩ := exists_regular
    have hw := tendsto_width (inv_pos.mpr ht.radius.1)
    have hp := (raised G Δ ht.radius i).continuous.continuousAt.tendsto.comp (hv.comp hw)
    refine ⟨_, (hp.const_smul (t ^ (-(a + I.length)))).congr' ?_⟩
    filter_upwards [hw.eventually self_mem_nhdsWithin,
      (hw.mono_right nhdsWithin_le_nhds).eventually_lt_const h.positive] with r hr hr'
    have he := h.jet_raise I i hr hr' ht
    rw [mul_inv_cancel_left₀ ht.radius.1.ne'] at he
    exact he.symm

theorem propagates (h : RadialFamily G Δ a R u) (I : List (Fin 3))
    (hr : 0 < r) (hr' : r < R) :
    Propagates G Δ (a + I.length) r (fun s => jet I (u s) 0) := by
  obtain ⟨v,hv⟩ := h.jet_limit I
  exact ⟨hr, fun _ ht => h.jet_scale I hr hr' ht,
    _, (hv.norm.eventually_lt_const (lt_add_one _)).mono fun _ he => he.le⟩



theorem jet_mode (h : RadialFamily G Δ a R u) (I : List (Fin 3)) {v : Space G Δ}
    (hv : Tendsto (fun r => jet I (u r) 0) (𝓝[>] 0) (𝓝 v)) :
    Mode G Δ (a + I.length) v := by
  intro t ht
  have hu := (flow G Δ t).continuous.continuousAt.tendsto.comp hv
  refine tendsto_nhds_unique hu ((hv.comp (tendsto_width ht.1)).const_smul
    (t ^ (a + I.length)) |>.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h.positive)] with r hr hr'
  simp only [Function.comp_apply, h.jet_scale I hr hr' ht, smul_smul,
    ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, one_smul]

end RadialFamily

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
