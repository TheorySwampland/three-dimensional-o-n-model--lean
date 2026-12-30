module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template
import Mathlib.Tactic.Ring

/-! A ladder followed by the dual matrix yields one coefficient of the
radial channel. Scaling the radial step scales its coefficient by the
corresponding power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
open Mobius.Table (Kit)

theorem entry_comp {κ ι μ : Type*} [Fintype κ] [Fintype ι] [Fintype μ]
    (i : κ) (j : ι) (L : (μ → ℝ) →L[ℝ] κ → ℝ) (M : (ι → ℝ) →L[ℝ] μ → ℝ) :
    entry i j (L.comp M) = ∑ l, entry i l L * entry l j M := by
  classical
  rw [entry_apply,ContinuousLinearMap.comp_apply,apply_eq_sum]
  rfl

namespace Channel

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : H →L[ℝ] H) (f : E →L[ℝ] H) (g : H →L[ℝ] E) (D : E →L[ℝ] E)

theorem rest_smul (β : ℝ) : rest (β • t) f g D = β • rest t f g D :=
  smul_mul_assoc _ _ _

theorem coefficient_smul (β : ℝ) (n : ℕ) :
    coefficient (β • t) f g D n = β^(n+1) • coefficient t f g D n := by
  rw [coefficient,coefficient,rest_smul,smul_pow,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_smul,smul_smul,pow_succ]

end Channel

namespace Realization

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {N : Tuning κ} {K : Kernel 2} {Δ : ℝ}
    {k : Kit κ} {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    (h : Realization F N K Δ k f g D) (hd : D = Ring.inverse (g.comp f))
    {o : F.Tables}
    (hV : Steady F.cost F.period_pos o (reference K Δ k F.protect F.ratio.val))
    (hu : IsUnit (matrix (bounded ((F.pairing o).form (reference K Δ k F.protect F.ratio.val)))))

include h hd

local notation "V" => reference K Δ k F.protect F.ratio.val
local notation "T₀" => radial K Δ F.ratio.val

theorem dual (i j : κ) : (F.dual hV hu).form V (i,j) = entry i j D := by
  rw [Frame.dual_form,h.pairing,hd]

theorem rungs (n : ℕ) (i j : κ) :
    (F.rungs (F.dual hV hu) rfl).form V (n,i,j) =
      F.rung (n+1) * entry i j (Channel.coefficient T₀ f g D n) := by
  let L := g.comp ((Channel.rest T₀ f g D ^ n).comp ((T₀).comp f))
  have he : Channel.coefficient T₀ f g D n = L.comp D := rfl
  erw [Frame.rungs_form (F.dual hV hu) rfl,he,entry_comp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.ladders,h.dual hd hV hu,mul_assoc]

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
