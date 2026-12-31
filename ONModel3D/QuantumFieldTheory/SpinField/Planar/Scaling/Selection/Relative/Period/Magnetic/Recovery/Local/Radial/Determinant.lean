module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Signal
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Analytic.Constructions


/-! The determinant and adjugate of the causal pencil are
analytic past every point of the closed unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


open Matrix
open scoped Matrix

variable [DecidableEq ι]

def pencil (A : ι → ι → ℕ → ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  1 - t • Matrix.of (fun i j => series (A i j) t)

theorem pencil_zero : (pencil A 0).det = 1 := by simp [pencil]

omit [Fintype ι] in
theorem pencil_entry (h : ∀ i j, fast (A i j)) (i j : ι) :
    AnalyticOnNhd ℝ (fun t => pencil A t i j) (Set.Icc 0 1) := by
  intro t ht
  simp only [pencil,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  exact analyticAt_const.sub (analyticAt_id.mul ((h i j).analytic _ ht))

theorem analytic_det {M : ℝ → Matrix ι ι ℝ}
    (h : ∀ i j, AnalyticOnNhd ℝ (fun t => M t i j) (Set.Icc 0 1)) :
    AnalyticOnNhd ℝ (fun t => (M t).det) (Set.Icc 0 1) := by
  intro t ht
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h (σ i) i _ ht)

theorem analytic_adjugate (h : ∀ i j, fast (A i j)) (i j : ι) :
    AnalyticOnNhd ℝ (fun t => (pencil A t).adjugate i j) (Set.Icc 0 1) := by
  simp only [adjugate_apply]
  refine analytic_det (M := fun t => (pencil A t).updateRow j (Pi.single i 1)) ?_
  intro a b t ht
  simp only [Matrix.updateRow_apply]
  by_cases ha : a = j
  · simp only [ite_eq_left ha]; exact analyticAt_const
  simp only [ite_eq_right ha]
  exact pencil_entry h a b t ht

theorem pencil_solve (A : ι → ι → ℕ → ℝ) (t : ℝ) (v z : ι → ℝ)
    (h : ∀ i, z i = v i + t*∑ j, series (A i j) t * z j) :
    (pencil A t).adjugate *ᵥ v = (pencil A t).det • z := by
  have he : pencil A t *ᵥ z = v := by
    rw [pencil,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
    funext i
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_iff_eq_add]
    exact h i
  rw [← he,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
