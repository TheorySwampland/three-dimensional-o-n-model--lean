module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Exterior
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

/-! Combine the initial modes of a trigonometric probability
channel. The constant frequency is represented by the empty
diagram, so total mass is exact for every parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Metric Critical
open Slot (Local Mass)
open UniqueCFT.Report (Law)
open Complex (I)
open scoped Classical

variable {κ J A : Type} [Fintype J] [Fintype A] {F : Frame κ} {u q d Δ σ : ℝ}
    {μ : FieldLaw 2} {Z : Field 2 → ℝ} {L : Table.Map (Local F u)}
    (g : Layout F u q) (η : Wide)

omit [Fintype J] in
theorem supported_sum {f : J → SpinTest 2} (hf : ∀ i, Supported q (f i))
    (b : J → ℝ) (s : Finset J) : Supported q (∑ i ∈ s, b i • f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Supported]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (tsupport_add ⇑(b i • f i) ⇑(∑ j ∈ s, b j • f j)).trans
      (Set.union_subset ((tsupport_smul_subset_right (fun _ => b i) ⇑(f i)).trans (hf i)) ih)

theorem combine (a : ℂ) (t : ℝ) :
    a.re * wave 1 t + a.im * wave I t = wave a t := by
  simp only [wave,one_mul,Complex.mul_re,Complex.I_re,Complex.I_im]
  ring

theorem integral_wave (hZ : MemLp Z 2 μ.toMeasure) (a : ℂ) (f : SpinTest 2) :
    a.re * (∫ ω, wave 1 (ω f) * Z ω ∂μ.toMeasure) +
    a.im * (∫ ω, wave I (ω f) * Z ω ∂μ.toMeasure) =
    ∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure := by
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((wave_integrable hZ 1 f).const_mul _) ((wave_integrable hZ I f).const_mul _)]
  exact integral_congr_ae (.of_forall fun ω => by
    dsimp only
    rw [← mul_assoc,← mul_assoc,← add_mul,combine])

def output (T : (J → ℝ) → Law A) (f : J → SpinTest 2) (a : A) (ω : Field 2) :=
  (T (fun j => ω (f j))).mass a

theorem Layout.channel (hσ : 0 < σ) (hΔ : 0 < Δ) (hu : 2*(Δ+2*σ)<3)
    (hs : Placement.loss F η.val ≤ σ) {T : (J → ℝ) → Law A} (hT : Trigonometric T)
    {f : J → SpinTest 2} (hf : ∀ i, Supported q (f i)) :
    ∃ U : ℝ → A → Mass F u, AnalyticAt ℝ U Δ ∧
      (∀ d, ∑ a, U d a = Report.vacuum F u η) ∧
      ∀ d, |d-Δ| ≤ σ → ∀ μ L Z, Exterior g η d μ L Z → ∀ a,
        N.eval _ (U d a) L = ∫ ω, output T f a ω * Z ω ∂μ.toMeasure := by
  obtain ⟨Θ,hΘ,o,b,p,hp,ht,he⟩ := hT.common
  let W := fun i => ∑ j, p i j • f j
  have hw (i) : Supported q (W i) := supported_sum hf _ _
  have modes (i : Θ) (a : ℂ) (ha : ‖a‖ ≤ 1) :
      ∃ Y : ℝ → Mass F u, AnalyticAt ℝ Y Δ ∧
        (i = o → ∀ d, Y d = a.re • Report.vacuum F u η) ∧
        ∀ d, |d-Δ| ≤ σ → ∀ μ L Z, Exterior g η d μ L Z →
          N.eval _ (Y d) L = ∫ ω, wave a (ω (W i)) * Z ω ∂μ.toMeasure := by
    by_cases h : i = o
    · subst i
      refine ⟨fun _ => a.re • Report.vacuum F u η,analyticAt_const,fun _ _ => rfl,?_⟩
      intro d _ μ L Z h
      have hz : W o = 0 := by simp [W,hp]
      simp only [map_smul,_root_.smul_apply,smul_eq_mul,h.vacuum,hz,map_zero,wave,
        Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,integral_const_mul]
    obtain ⟨Y,hY,hy⟩ := g.mode η hσ hΔ hu hs (hw i) ha
    exact ⟨Y,hY,fun h' => (h h').elim,hy⟩
  choose C hC h₀ hc using fun i => modes i 1 (by simp)
  choose S hS _ hs' using fun i => modes i I (by simp)
  let U := fun (d : ℝ) (a : A) => ∑ i, ((b a i).re • C i d + (b a i).im • S i d)
  refine ⟨U,?_,?_,?_⟩
  · exact AnalyticAt.pi (f := fun a d => U d a) fun a =>
      Finset.analyticAt_fun_sum _ fun i _ =>
        ((show AnalyticAt ℝ (fun _ : ℝ => (b a i).re) Δ from analyticAt_const).smul
          (hC i)).add ((show AnalyticAt ℝ (fun _ : ℝ => (b a i).im) Δ from
            analyticAt_const).smul (hS i))
  · intro d
    unfold U
    rw [sum_comm]
    rw [sum_eq_single_of_mem o (mem_univ _)]
    · rw [sum_add_distrib,← sum_smul,← sum_smul,← Complex.re_sum,← Complex.im_sum,ht]
      simp [h₀ o rfl]
    intro i _ hi
    rw [sum_add_distrib,← sum_smul,← sum_smul,← Complex.re_sum,← Complex.im_sum,ht]
    simp [hi]
  intro d hd μ L Z h a
  have hv (ω : Field 2) : output T f a ω = ∑ i, wave (b a i) (ω (W i)) := by
    have hh := congrArg Complex.re (he (fun j => ω (f j)) a)
    simpa only [output,Complex.ofReal_re,Complex.re_sum,wave,W,map_sum,map_smul,
      smul_eq_mul] using hh
  unfold U
  simp only [map_sum,map_add,map_smul,_root_.sum_apply,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul,hc _ d hd μ L Z h,hs' _ d hd μ L Z h,
    integral_wave h.moment]
  rw [← integral_finsetSum _ (fun i _ => wave_integrable h.moment (b a i) (W i))]
  exact integral_congr_ae (.of_forall fun ω => by dsimp only; rw [hv,sum_mul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
