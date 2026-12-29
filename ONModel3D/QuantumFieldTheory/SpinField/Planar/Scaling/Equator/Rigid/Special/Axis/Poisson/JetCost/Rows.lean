module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.JetCost.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.JetCost.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith


/-! Hilbert jets seen by a fixed dominated spectrum in the row under study. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Spectral
namespace CostJet

variable {q b C : ℝ} {σ : Measure ℝ} {g : ℝ → ℝ}

noncomputable def input (q : ℝ) (g : ℝ → ℝ) (j : ℕ) (s : ℝ) :=
  profile q (jet q g 0 j) 0 s

noncomputable def output (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q)
    (X : ℕ → ℝ → Lp ℂ 2 (weight q)) (j : ℕ) (s : ℝ) :=
  transfer q h (X j s)

theorem trained (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Rule q (input q g) := by
  obtain ⟨δ,hd,B,_,hj⟩ := jet_profile hq hg hc
  intro i hi s
  have hu := (hj 0 i (by omega) 0 (by rw [abs_zero]; exact hd) s).2.2 (by omega)
    (A := fun t => 0) (S := fun t => t) (u := s) rfl rfl contDiff_const contDiff_id
  unfold input
  simpa only [deriv_const',deriv_id'',zero_smul,one_smul,zero_add,mul_one] using hu

theorem send (h : σ ≤ ENNReal.ofReal C • weight q)
    {X : ℕ → ℝ → Lp ℂ 2 (weight q)} (hr : Rule q X) :
    Rule q (output q h X) := by
  intro i hi s
  have hd := ((transfer q h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hr i hi s)
  rw [map_add,map_smul] at hd
  exact hd

theorem law (hq : 0 < q) (hb : 0 < b) :
    Rule q (reference q b) :=
  fun _ hj => reference_deriv hq hb hj

theorem ceiling (hq : 0 < q) (hb : 0 < b) (h : σ ≤ ENNReal.ofReal C • weight q) :
    ∃ K > (0:ℝ), ∀ j : ℕ, j ≤ 2 → ∀ s, ‖output q h (reference q b) j s‖ ≤ K := by
  obtain ⟨B,hB,hh⟩ := reference_bound hq hb
  refine ⟨1+‖transfer q h‖*B,by positivity,fun j hj s => ?_⟩
  exact ((transfer q h).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hh j hj s) (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))

theorem agree (hq : 0 < q) (hb : 0 < b) (h : σ ≤ ENNReal.ofReal C • weight q) {η : ℝ}
    (he : 0 < η) :
    ∃ g : ℝ → ℝ, (∀ x, g (-x) = g x) ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ j : ℕ, j ≤ 2 → ∀ s,
        ‖output q h (input q g) j s - output q h (reference q b) j s‖ ≤ η := by
  obtain ⟨g,hg,hr,hc,hh⟩ := compare hq hb (div_pos he (by positivity : 0 < 1+‖transfer q h‖))
  refine ⟨g,hg,hr,hc,fun j hj s => ?_⟩
  rw [output,output,← map_sub]
  refine ((transfer q h).le_opNorm _).trans ?_
  have hu : ‖transfer q h‖ ≤ 1 + ‖transfer q h‖ := le_add_of_nonneg_left zero_le_one
  exact (mul_le_mul hu (hh j hj s) (norm_nonneg _) (by positivity)).trans_eq
    (mul_div_cancel₀ η (by positivity))
end CostJet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
