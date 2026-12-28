module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Smear
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spatial concentration directly in a common physical diamond.
The two opposite wedges bound every approximating form, so finiteness
of the limiting logarithmic moment does not have to be assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open UniqueCFT.Geometry Wedge Sector Filter Set MeasureTheory Projection.Axis
open UniqueCFT.Geometry.Cone (vertical tilted)
open scoped Topology Real ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : ClosedSubmodule ℝ E} {x : E} {Y : ℕ → E} {B : ℕ → ℝ} {b : ℝ}

theorem finite_limit (hx : Tendsto Y atTop (𝓝 x)) (hm : ∀ n, Y n ∈ K)
    (hi : ∀ n, FiniteForm K (Y n)) (hb : Tendsto B atTop (𝓝 b))
    (hh : ∀ n, form K (Y n) ≤ B n) :
    x ∈ K ∧ FiniteForm K x ∧ form K x ≤ b := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f := fun n => resolvent K (Y n)
  let g := resolvent K x
  have h₀ : x ∈ K := K.isClosed.mem_of_tendsto hx (Eventually.of_forall hm)
  have hf (n : ℕ) : Integrable (f n) μ := hi n
  have hn (n : ℕ) : 0 ≤ᵐ[μ] f n :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => resolvent_nonneg (hm n) ht
  have hg : 0 ≤ᵐ[μ] g :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => resolvent_nonneg h₀ ht
  have hc : ContinuousOn g (Ioi 0) := (continuousOn_value _ x).sub
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ ht => (add_pos one_pos (mem_Ioi.mp ht)).ne'))
  have hp : 0 < 2 * π := by positivity
  have hu : (∫⁻ t, ENNReal.ofReal (g t) ∂μ) ≤ ENNReal.ofReal (b * (2 * π)) := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
      (fun n => (hf n).aemeasurable.ennreal_ofReal)).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr ?_
      intro y hy
      have hy' : y ≠ ∞ := (hy.trans ENNReal.ofReal_lt_top).ne
      have hyt : y.toReal < g t := by
        by_contra! h
        exact hy.not_ge ((ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal hy'))
      have hlim : g t ≤ liminf (fun n => f n t) atTop := resolvent_lower hx K ht
      filter_upwards [eventually_lt_of_lt_liminf (hyt.trans_le hlim)
        (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n =>
          resolvent_nonneg (hm n) ht))] with n hn'
      exact (ENNReal.ofReal_toReal hy').symm.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hn')
    refine (liminf_le_liminf ?_).trans_eq (ENNReal.tendsto_ofReal (hb.mul_const _)).liminf_eq
    filter_upwards with n
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (hn n)]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mp (hh n))
  have hj : Integrable g μ := ⟨hc.aestronglyMeasurable measurableSet_Ioi,
    (hasFiniteIntegral_iff_ofReal hg).mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  have hbp := ge_of_tendsto hb (Eventually.of_forall fun n => (form_nonneg (hm n)).trans (hh n))
  rw [← ofReal_integral_eq_lintegral_ofReal hj hg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hbp hp.le)] at hu
  exact ⟨h₀, hj, (div_le_iff₀ hp).mpr hu⟩

variable [CompleteSpace E] {N : Network E} {e T t : ℝ} {energy : ℕ → ℝ}

theorem Chart.vertical_bound (h : Chart N) (hs : Supports N x T e) (ht : T ≤ t) :
    verticalForm N x t ≤ t * e / 2 := by
  have hw (θ : ℝ) : verticalForm N x t ≤ form (N (wedge t 0 θ)) x := by
    have hi : cone (vertical t) ⊆ wedge t 0 θ := by
      rw [← tilted_one t θ]
      exact tilt_in_wedge (hs.positive.trans_le ht) zero_le_one θ
    exact form_mono (V := LinearIsometry.id) (fun _ hz => h.mono hi hz)
      (h.vertical_endpoint hs ht).finite (hs.finite t ht θ)
  obtain ⟨a, b, hf⟩ := hs.wedgeForm t ht
  have hh := add_le_add (hw 0) (hw (0 + π))
  rw [hf, hf, Real.cos_add_pi, Real.sin_add_pi] at hh
  linarith only [hh]

theorem Chart.vertical_limit (h : Chart N) (hs : ∀ n, Supports N (Y n) T (energy n))
    (hx : Tendsto Y atTop (𝓝 x)) (he : Tendsto energy atTop (𝓝 e)) (ht : T ≤ t) :
    x ∈ N (cone (vertical t)) ∧ Admits N x (vertical t) ∧ verticalForm N x t ≤ t * e / 2 := by
  obtain ⟨hm, hi, hb⟩ := finite_limit hx (fun n => h.vertical_mem (hs n) ht)
    (fun n => (h.vertical_endpoint (hs n) ht).finite) ((he.const_mul t).div_const 2)
    (fun n => h.vertical_bound (hs n) ht)
  exact ⟨hm, ⟨h.standard_disk (Transfer.vertical_disk (hs 0).positive ht), hi⟩, hb⟩

/-- Take the limiting vector in the ambient standard diamond itself,
so that the same real graph can be used for the lower strip test. -/
theorem Chart.physical (h : Chart N) (ha : ∀ n, Constants N (Y n))
    (hs : ∀ n, Supports N (Y n) T (energy n))
    (hx : Tendsto Y atTop (𝓝 x)) (he : Tendsto energy atTop (𝓝 e)) :
    Smearing (verticalForm N x) T e := by
  have hl (u : ℝ) (hu : T ≤ u) := h.vertical_limit hs hx he hu
  refine h.smearing (A := fun u => N (cone (vertical u))) ?_ (hl _ le_rfl).1
    (fun _ hu => (hl _ hu).2.1.finite) he ha hs ?_
  · intro u hu v _ huv
    exact h.mono (cone_anti (Transfer.vertical_disk ((hs 0).positive.trans_le hu) huv).upper)
  exact fun _ _ => ⟨LinearIsometry.id, fun _ hz => hz, hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
