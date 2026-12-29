module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtLetter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ReportLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! An inverse letter likelihood is a fixed finite test. Its true
posterior is essentially bounded, so multiplying by it remains
continuous for the Hilbert norm on the regular space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference Reference.LocalTest Meet Meet.Reading Meet.Reading.Orbit
open MeasureTheory Filter Finset
open scoped Topology Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

private theorem posterior_bounded (hk : K.push q = q) (S : Finset Site)
    (a : (↥(K.support S) → A) → ℝ) :
    ∃ B : ℝ, ∀ᵐ z ∂q.toMeasure, ‖Orbit.step hk ((Hilbert.tests q).expand (K.support S) a) z‖ ≤ B := by
  let B := ∑ x, ‖a x‖
  let f := (Hilbert.tests q).expand (K.support S) a
  let g := Orbit.step hk f
  let u (n : ℕ) := Reverse.stage (source hk) K q (cubes.box n) f
  have hu (T : Finset Site) (hs : K.support S ⊆ K.support T) (y : ↥T → A) :
      ‖Reverse.average K q T (source hk) y f‖ ≤ B := by
    have ha (x : ↥(K.support T) → A) : ‖(source hk).average (K.support T) x f‖ ≤ B := by
      unfold f
      rw [(source hk).average_expand hs]
      exact single_le_sum (f := fun z => ‖a z‖) (fun _ _ => norm_nonneg _) (mem_univ _)
    apply le_of_mul_le_mul_left _ ((source hk).positive T y)
    rw [← Real.norm_of_nonneg ((source hk).positive T y).le,← norm_mul,
      Real.norm_of_nonneg ((source hk).positive T y).le,
      Reverse.pair T (source hk) hk (source hk)]
    refine (norm_sum_le _ _).trans ?_
    have hz : ∑ x, Reverse.joint K q T x y = entries q T y := by rw [Reverse.coarse,hk]
    rw [← hz,sum_mul]
    exact sum_le_sum fun x _ => by
      rw [norm_mul,Real.norm_of_nonneg (Reverse.joint_nonneg K q T x y)]
      exact mul_le_mul_of_nonneg_left (ha x) (Reverse.joint_nonneg K q T x y)
  obtain ⟨N,hN⟩ := cubes.cover S
  have ht := tendstoInMeasure_of_tendsto_Lp (Reverse.convergence (source hk) hk f)
  obtain ⟨l,hl,he⟩ := ht.exists_seq_tendsto_ae
  refine ⟨B,?_⟩
  have hs (n : ℕ) : ∀ᵐ z ∂q.toMeasure, N ≤ l n → ‖u (l n) z‖ ≤ B := by
    unfold u
    rw [Reverse.stage,Reverse.box_apply]
    filter_upwards [Meet.Terminal.evaluate_word q (cubes.box (l n))
      (fun y => Reverse.average K q _ (source hk) y f)] with z hz
    intro hn
    rw [show _ = _ from hz]
    exact hu _ (Reverse.support K (hN.trans (cubes.increase hn))) _
  filter_upwards [he,ae_all_iff.mpr hs] with z hz ha
  exact le_of_tendsto hz.norm ((hl.tendsto_atTop.eventually (eventually_ge_atTop N)).mono
    (fun n hn => ha n hn))

variable (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)

theorem atLetter_continuous : Continuous (atLetter e i x) := by
  obtain ⟨B,hB⟩ := posterior_bounded hk {i} (fun y => ((K.block {i} y).mass x)⁻¹)
  refine ((atLetter e i x).mkContinuous |B| ?_).continuous
  intro f
  refine (condition_le i _).trans ((cut_le {i} x _).trans ?_)
  let R := reverse e (undoLetter e i x)
  rw [← Real.norm_eq_abs,← norm_smul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [times_ae R f,hB,Lp.coeFn_smul B f.val] with z hz hn hs
  change ‖(times R f).val z‖ ≤ ‖(B • f.val) z‖
  rw [hz,hs,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hn.trans (le_abs_self _)) (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
