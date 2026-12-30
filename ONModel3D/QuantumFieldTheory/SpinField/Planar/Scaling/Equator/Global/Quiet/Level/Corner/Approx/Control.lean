module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Limits of commutant preparations with a common bound on the
weighted entropy and mass. This class allows subtraction before the
limit, even if the prepared vectors approach zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx

open Filter MeasureTheory Set
open Level.Relative
open Corner.Mix
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t C D : ℝ}
    {Y V : H →L[ℂ] H}

/-- A common bound on preparations converging in the Hilbert norm. -/
def Controlled (M : VonNeumannAlgebra H) (x Ω : H) (C : ℝ) : Prop :=
  ∃ Y : ℕ → H →L[ℂ] H, (∀ n, Y n ∈ M.commutant) ∧
    Tendsto (fun n => Y n Ω) atTop (𝓝 x) ∧ ∀ n, budget M (Y n Ω) Ω ≤ C

theorem controlled (hY : Y ∈ M.commutant) (hC : budget M (Y Ω) Ω ≤ C) :
    Controlled M (Y Ω) Ω C :=
  ⟨fun _ => Y,fun _ => hY,tendsto_const_nhds,fun _ => hC⟩

theorem Controlled.weaken (h : Controlled M x Ω C) (hl : C ≤ D) : Controlled M x Ω D := by
  obtain ⟨Y,hY,ht,hb⟩ := h
  exact ⟨Y,hY,ht,fun n => (hb n).trans hl⟩

theorem Controlled.smul (h : Controlled M x Ω C) (hp : 0 < p) :
    Controlled M ((p:ℂ) • x) Ω (p^2 * C) := by
  obtain ⟨Y,hY,ht,hb⟩ := h
  refine ⟨fun n => (p:ℂ) • Y n,fun n => M.commutant.toStarSubalgebra.smul_mem (hY n) _,
    tendsto_const_nhds.smul ht,fun n => ?_⟩
  rw [smul_apply,budget_smul hp]
  exact mul_le_mul_of_nonneg_left (hb n) (sq_nonneg _)

theorem Controlled.sub (h : Controlled M x Ω C) (h' : Controlled M y Ω D)
    (hm : Approximable M) (hΩ : ‖Ω‖ = 1) : Controlled M (x-y) Ω (6*(C+D)) := by
  obtain ⟨Y,hY,ht,hb⟩ := h
  obtain ⟨V,hV,hu,hc⟩ := h'
  refine ⟨fun n => Y n - V n,fun n => sub_mem (hY n) (hV n),ht.sub hu,fun n => ?_⟩
  have hs := sum_bound hm hΩ (hY n) (neg_mem (hV n))
  rw [neg_apply,budget_neg,← sub_eq_add_neg] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add (hb n) (hc n)) (by positivity))

theorem Controlled.norm_sq (h : Controlled M x Ω C) (hΩ : ‖Ω‖ = 1) : ‖x‖^2 ≤ C := by
  obtain ⟨Y,_,ht,hb⟩ := h
  refine le_of_tendsto (ht.norm.pow 2) (Eventually.of_forall fun n => ?_)
  exact (le_add_of_nonneg_left (reading_nonneg M (Y n Ω) hΩ)).trans (hb n)

theorem Controlled.limit (h : Controlled M x Ω C) (hΩ : ‖Ω‖ = 1) :
    Admissible M x Ω ∧ reading M x Ω ≤ 2*C := by
  have hc := (sq_nonneg _).trans (h.norm_sq hΩ)
  by_cases hx : x = 0
  · rw [hx,reading_zero]
    exact ⟨admissible_zero _ _,mul_nonneg zero_le_two hc⟩
  obtain ⟨Y,hY,ht,hb⟩ := h
  have hs : Supported M x Ω := by
    intro a ha he
    refine tendsto_nhds_unique ((a.continuous.tendsto _).comp ht) ?_
    exact tendsto_const_nhds.congr fun n => ((prepared hΩ (hY n)).support a ha he).symm
  classical
  let f (n : ℕ) := if Y n Ω = 0 then Ω else direction (Y n Ω)
  have hf : (fun n => direction (Y n Ω)) =ᶠ[atTop] f :=
    (ht.eventually_ne hx).mono fun n hn => (ite_eq_right hn).symm
  have hp (n : ℕ) : ‖f n‖ = 1 ∧ FiniteAt M (f n) Ω := by
    unfold f
    split
    · exact ⟨hΩ,(relative_self M hΩ).1⟩
    next hn => exact ⟨norm_direction hn,(prepared hΩ (hY n)).finite hn⟩
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have he : ∀ᶠ n in atTop, cost M (f n) Ω ≤ C / (‖x‖^2/2) := by
    filter_upwards [hf,(ht.norm.pow 2).eventually_const_lt (half_lt_self hn)] with n hh hl
    rw [le_div_iff₀' (half_pos hn)]
    refine (mul_le_mul_of_nonneg_right hl.le (show 0 ≤ cost M (f n) Ω from
      relative_nonneg M (hp n).1 hΩ)).trans ?_
    rw [← hh]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hb n)
  obtain ⟨hi,hr⟩ := lower ((direction_tendsto hx ht).congr' hf)
    (tendsto_const_nhds (x := Ω)) (fun n => (hp n).1) (fun _ => hΩ)
    (norm_direction hx) hΩ (fun n => (hp n).2) he
  rw [le_div_iff₀' (half_pos hn)] at hr
  refine ⟨⟨hs,fun _ => hi⟩,?_⟩
  unfold reading cost
  linarith only [hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx
