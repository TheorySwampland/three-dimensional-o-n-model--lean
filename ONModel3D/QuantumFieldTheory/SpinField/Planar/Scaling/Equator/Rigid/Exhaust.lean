module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Form
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Module

/-!
Passage up to a closed real space from spaces contained in it. Graph
trials approximate in both coordinates, including for a multivalued
Tomita relation. Only the two end spaces need a logarithmic moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Projection.Axis UniqueCFT.Modular ClosedSubmodule Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K L M : ClosedSubmodule ℝ E} {F : ℕ → ClosedSubmodule ℝ E} {x : E} {t : ℝ}

theorem resolvent_le (h : K ≤ L) (x : E) (ht : 0 < t) : resolvent K x t ≤ resolvent L x t :=
  resolvent_mono (V := LinearIsometry.id) (fun _ hy => h hy) x ht

theorem FiniteForm.between (h : FiniteForm K x) (k : FiniteForm M x) (hl : K ≤ L)
    (hu : L ≤ M) : FiniteForm L x := by
  have hc : ContinuousOn (resolvent L x) (Ioi 0) := by
    apply (continuousOn_value L x).sub
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ hv => (add_pos one_pos (mem_Ioi.mp hv)).ne')
  refine integrable_of_le_of_le (hc.aestronglyMeasurable measurableSet_Ioi) ?_ ?_ h k
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact resolvent_le hl x hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact resolvent_le hu x hs

def Approximates (F : ℕ → ClosedSubmodule ℝ E) (K : ClosedSubmodule ℝ E) : Prop :=
  ∀ x ∈ K, ∃ X : ℕ → E, (∀ n, X n ∈ F n) ∧ Tendsto X atTop (𝓝 x)

theorem Approximates.relation (h : Approximates F K) {a b : E} (hr : Relation K a b) :
    ∃ A B : ℕ → E, (∀ n, Relation (F n) (A n) (B n)) ∧
      Tendsto A atTop (𝓝 a) ∧ Tendsto B atTop (𝓝 b) := by
  obtain ⟨p, hp, ep⟩ := h _ hr.1
  obtain ⟨w, hw, ew⟩ := mem_mulI_iff.mp hr.2
  obtain ⟨q, hq, eq⟩ := h _ hw
  let r := fun n => Complex.I • q n
  have er : Tendsto r atTop (𝓝 (a - b)) := by
    rw [ew]
    exact tendsto_const_nhds.smul eq
  refine ⟨fun n => (2 : ℝ)⁻¹ • (p n + r n), fun n => (2 : ℝ)⁻¹ • (p n - r n), ?_, ?_, ?_⟩
  · intro n
    constructor
    · convert hp n using 1
      module
    · have hv : r n ∈ (F n).mulI := mulI_mem (hq n)
      convert hv using 1
      module
  · simpa only [show (2 : ℝ)⁻¹ • ((a + b) + (a - b)) = a by module] using
      (ep.add er).const_smul ((2 : ℝ)⁻¹)
  · simpa only [show (2 : ℝ)⁻¹ • ((a + b) - (a - b)) = b by module] using
      (ep.sub er).const_smul ((2 : ℝ)⁻¹)

theorem Approximates.value_limit (h : Approximates F K) (hu : ∀ n, F n ≤ K)
    (x : E) (ht : 0 < t) :
    Tendsto (fun n => value (F n) x t) atTop (𝓝 (value K x t)) := by
  apply tendsto_order.mpr
  refine ⟨?_, fun y hy => Eventually.of_forall fun n =>
    (value_mono (V := LinearIsometry.id) (fun _ => (hu n ·)) x ht).trans_lt hy⟩
  intro y hy
  have hex : ∃ a b, Relation K a b ∧ y < trial x t a b := by
    by_contra! hn
    exact hy.not_ge (value_le hn)
  obtain ⟨_, _, hr, hv⟩ := hex
  obtain ⟨A, B, hR, hA, hB⟩ := h.relation hr
  have hc : Continuous (fun p : E × E => trial x t p.1 p.2) := by unfold trial; fun_prop
  filter_upwards [((hc.tendsto _).comp (hA.prodMk_nhds hB)).eventually_const_lt hv] with n hn
  exact hn.trans_le (trial_le _ ht (hR n))

theorem Approximates.form_limit (h : Approximates F K) (hl : ∀ n, L ≤ F n)
    (hu : ∀ n, F n ≤ K) (hi : FiniteForm L x) (hj : FiniteForm K x) :
    Tendsto (fun n => form (F n) x) atTop (𝓝 (form K x)) := by
  unfold form
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence
    (fun t => ‖resolvent L x t‖ + ‖resolvent K x t‖)
    (fun n => (hi.between hj (hl n) (hu n)).aestronglyMeasurable)
    (hi.norm.add hj.norm) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Real.norm_eq_abs]
    exact (abs_le_max_abs_abs (resolvent_le (hl n) x ht)
      (resolvent_le (hu n) x ht)).trans
        (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h.value_limit hu x ht).sub_const _

/-- Standardness and the finite form condition at the space in
question. No global analytic-vector assumption enters this predicate. -/
structure Endpoint (K : ClosedSubmodule ℝ E) (x : E) : Prop where
  standard : ∃ S : StandardSubspace E, S.toClosedSubmodule = K
  finite : FiniteForm K x

theorem Endpoint.between (h : Endpoint K x) (k : Endpoint M x) (hl : K ≤ L)
    (hu : L ≤ M) : Endpoint L x := by
  refine ⟨?_, h.finite.between k.finite hl hu⟩
  have hi {A B : ClosedSubmodule ℝ E} (ha : A ≤ B) : A.mulI ≤ B.mulI := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_mulI_iff.mp hy
    exact mulI_mem (ha hw)
  obtain ⟨S, rfl⟩ := h.standard
  obtain ⟨T, rfl⟩ := k.standard
  exact ⟨⟨L, eq_bot_mono (inf_le_inf hu (hi hu)) T.IsSeparating,
    eq_top_mono (sup_le_sup hl (hi hl)) S.IsCyclic⟩, rfl⟩

theorem Endpoint.mono (h : Endpoint K x) (k : Endpoint L x) (hl : K ≤ L) :
    form K x ≤ form L x :=
  form_mono (V := LinearIsometry.id) (fun _ => (hl ·)) h.finite k.finite

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
