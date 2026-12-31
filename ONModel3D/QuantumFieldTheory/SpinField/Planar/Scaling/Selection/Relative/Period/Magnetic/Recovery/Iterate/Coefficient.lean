module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Observe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Cancel

/-! Convergence of all vector coefficients follows by adjoining one
tangent variable at a time. The number of derivatives is fixed before
the iteration tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open Filter MvPowerSeries
open Magnetic.Germ (formal constant)
open scoped Topology

variable {ι E Y : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "Z" => (ι → ℝ)

omit [CompleteSpace Y] in
theorem read_zero (x : Z → Y) : Reads 0 x (x 0) := by
  intro L
  rw [coeff_zero_eq_constantCoeff_apply,constant]
  rfl

def Converges (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (d : ι →₀ ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Z × E → E) (x : ℕ → Z → E) (a : Z → E), Orbit f x a →
    ∀ H : Z × E → Y, (∀ k, AnalyticAt ℝ H (0,x k 0)) → AnalyticAt ℝ H (0,a 0) →
      ∃ (y : ℕ → Y) (b : Y), (∀ k, Reads d (series (x k) H) (y k)) ∧
        Reads d (series a H) b ∧ Tendsto y atTop (𝓝 b)

theorem converges (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (d : ι →₀ ℕ) : Converges Y d := by
  induction d using Residue.Prepare.mono_induction with
  | zero =>
    intro E _ _ _ f x a h H _ ha
    have ht : Tendsto (fun k => (0,x k 0)) atTop (𝓝 ((0:Z),a 0)) :=
      tendsto_const_nhds.prodMk_nhds h.limit
    exact ⟨fun k => H (0,x k 0),H (0,a 0),fun k => read_zero _,read_zero _,
      ha.continuousAt.tendsto.comp ht⟩
  | step d i ih =>
    intro E _ _ _ f x a h H hk ha
    obtain ⟨y,b,hy,hb,ht⟩ := ih (E × E) _ _ _ (h.lifted (Pi.single i 1))
      (slope i H) (fun k => slope_analytic i (hk k) _) (slope_analytic i ha _)
    exact ⟨_,_,fun k => (hy k).succ i (h.orbit k) (hk k),hb.succ i h.branch ha,
      ht.const_smul _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
