module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Window
import UniqueCFT.Entropy.Kosaki.Passage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A modular form on a real graph, without an ambient standardness
requirement. Its resolvent integrand is nonnegative on local vectors.
Under an isometric inclusion a fixed graph trial gives a lower test for
the smeared vectors in the larger space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm Projection.Axis
open ClosedSubmodule MeasureTheory Filter Set
open scoped InnerProductSpace Topology Real

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K J : ClosedSubmodule ℝ H}
    {L : ClosedSubmodule ℝ E} {V : H →ₗᵢ[ℂ] E} {x : H} {t : ℝ}

def resolvent (K : ClosedSubmodule ℝ H) (x : H) (t : ℝ) :=
  value K x t - ‖x‖ ^ 2 / (1 + t)

def form (K : ClosedSubmodule ℝ H) (x : H) :=
  (∫ t in Ioi (0 : ℝ), resolvent K x t) / (2 * π)

def FiniteForm (K : ClosedSubmodule ℝ H) (x : H) :=
  IntegrableOn (resolvent K x) (Ioi 0)

theorem form_standard [CompleteSpace H] (S : StandardSubspace H) (x : H) :
    form S.toClosedSubmodule x = entropy S x / (2 * π) := by
  unfold form entropy
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht =>
    congrArg (· - _) (value_standard S x ht)

theorem resolvent_nonneg (hx : x ∈ K) (ht : 0 < t) : 0 ≤ resolvent K x t := by
  let a := (1 + t)⁻¹
  have hp : 0 < a := by unfold a; positivity
  have hu : a • x ∈ K := K.smul_mem _ hx
  have hr : Relation K (a • x) (a • x) :=
    ⟨K.add_mem hu hu, by rw [sub_self]; exact zero_mem _⟩
  refine sub_nonneg.mpr (le_trans ?_ (trial_le x ht hr))
  rw [trial, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg hp.le]
  unfold a
  exact le_of_eq (by field_simp; ring)

theorem form_nonneg (hx : x ∈ K) : 0 ≤ form K x := by
  refine div_nonneg (integral_nonneg_of_ae ?_) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact resolvent_nonneg hx ht

theorem resolvent_mono (hu : ∀ z ∈ K, V z ∈ L) (x : H) (ht : 0 < t) :
    resolvent K x t ≤ resolvent L (V x) t := by
  rw [resolvent, resolvent, V.norm_map]
  exact sub_le_sub (value_mono hu x ht) le_rfl

theorem form_mono (hu : ∀ z ∈ K, V z ∈ L) (hi : FiniteForm K x)
    (hj : FiniteForm L (V x)) : form K x ≤ form L (V x) := by
  refine div_le_div_of_nonneg_right (integral_mono_ae hi hj ?_) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact resolvent_mono hu x ht

theorem resolvent_lower {X : ℕ → H} (hX : Tendsto X atTop (𝓝 x)) (K : ClosedSubmodule ℝ H)
    (ht : 0 < t) : resolvent K x t ≤ liminf (fun n => resolvent K (X n) t) atTop := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => resolvent K (X n) t) := by
    have hu := ((hX.norm.pow 2).div_const t).eventually_le_const (lt_add_one _)
    refine isBoundedUnder_of_eventually_le (a := ‖x‖ ^ 2 / t + 1) (hu.mono fun n hn => ?_)
    exact (sub_le_self _ (by positivity)).trans
      ((value_le fun a b _ => trial_bound (X n) a b ht).trans hn)
  apply sub_le_iff_le_add.mpr
  apply value_le
  intro a b hab
  apply sub_le_iff_le_add.mp
  let f := fun y : H => trial y t a b - ‖y‖ ^ 2 / (1 + t)
  have hc : Continuous f := by unfold f trial; fun_prop
  have hh := (hc.tendsto x).comp hX
  have he : ∀ᶠ n in atTop, (f ∘ X) n ≤ resolvent K (X n) t :=
    Eventually.of_forall fun n => sub_le_sub (trial_le _ ht hab) le_rfl
  exact hh.liminf_eq.symm.trans_le (liminf_le_liminf he hh.isBoundedUnder_ge
    hb.isCoboundedUnder_ge)

theorem form_lower {X : ℕ → E} (hu : ∀ z ∈ K, V z ∈ L)
    (hX : Tendsto X atTop (𝓝 (V x))) (hr : ∀ n, X n ∈ L)
    (hi : FiniteForm K x) (hj : ∀ n, FiniteForm L (X n)) :
    ∀ w < form K x, ∀ᶠ n in atTop, w < form L (X n) := by
  intro w hw
  have hp : 0 < 2 * π := by positivity
  rw [form, lt_div_iff₀ hp] at hw
  have he := UniqueCFT.Entropy.Kosaki.eventually_integral_ge_of_liminf
    (F := fun n => resolvent L (X n)) hj hi (fun n _ ht => resolvent_nonneg (hr n) ht)
    (fun _ ht => (resolvent_mono hu x ht).trans (resolvent_lower hX L ht))
    (half_pos (sub_pos.mpr hw))
  filter_upwards [he] with n hn
  rw [form, lt_div_iff₀ hp]
  linarith only [hw, hn]

/-- Transfer from actual spatial smearings to the real axis graph.
The embedding can depend on the diamond. -/
theorem smearing_of_graph {A : ℝ → ClosedSubmodule ℝ H} {B : ℝ → ClosedSubmodule ℝ E}
    {T e : ℝ} {Y : ℕ → E} {energy : ℕ → ℝ}
    (hm : MonotoneOn A (Ici T)) (hx : x ∈ A T) (hi : ∀ u, T ≤ u → FiniteForm (A u) x)
    (he : Tendsto energy atTop (𝓝 e))
    (hd : ∀ n, Disk (fun u => form (B u) (Y n)) T (energy n))
    (hb : ∀ u, T < u → ∀ n, Y n ∈ B u ∧ FiniteForm (B u) (Y n))
    (hu : ∀ u, T < u → ∃ U : H →ₗᵢ[ℂ] E,
      (∀ z ∈ A u, U z ∈ B u) ∧ Tendsto Y atTop (𝓝 (U x))) :
    Smearing (fun u => form (A u) x) T e := by
  refine ⟨fun u h => form_nonneg (hm (mem_Ici.mpr le_rfl) h h hx), ?_,
    fun n u => form (B u) (Y n), energy, hd, he, ?_⟩
  · intro u hu v hv huv
    exact form_mono (V := LinearIsometry.id) (fun _ hz => hm hu hv huv hz)
      (hi u hu) (hi v hv)
  · intro u ht
    obtain ⟨_, hU, hY⟩ := hu u ht
    exact form_lower hU hY (fun n => (hb u ht n).1) (hi u ht.le)
      (fun n => (hb u ht n).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
