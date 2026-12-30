module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The implicit period equation with its prescribed reference column,
normalization and observable projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
open Mobius.Table (Kit)

namespace Realization

variable {κ ι : Type} [Fintype κ] [Fintype ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r : ℕ}
    {F : Frame κ} {N : Tuning κ} {K : Kernel 2} {Δ q : ℝ}
    {k : Kit κ} {f : (κ → ℝ) →L[ℝ] Space (magneticExtension K) Δ}
    {g : Space (magneticExtension K) Δ →L[ℝ] κ → ℝ} {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    (h : Realization F N K Δ k f g D) (hd : D = Ring.inverse (g.comp f))
    {o : F.Tables}
    (hV : Steady F.cost F.period_pos o (reference K Δ k F.protect F.ratio.val))
    (hu : IsUnit (matrix (bounded ((F.pairing o).form (reference K Δ k F.protect F.ratio.val)))))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t₀ : H →L[ℝ] H} {f₀ : (ι → ℝ) →L[ℝ] H} {g₀ : H →L[ℝ] ι → ℝ}
    {D₀ : (ι → ℝ) →L[ℝ] ι → ℝ} {e : (Fin r → ℝ) →L[ℝ] H}
    {P : (κ → ℝ) →L[ℝ] ι → ℝ} {S : (ι → ℝ) →L[ℝ] κ → ℝ} {J : (ι → ℝ) →L[ℝ] Fin r → ℝ}

include h hd

local notation "V" => reference K Δ k F.protect F.ratio.val

theorem equation
    (h₀ : ∀ n, Channel.coefficient t₀ f₀ g₀ D₀ n =
      P.comp ((Channel.coefficient (radial K Δ F.ratio.val) f g D n).comp S))
    (hc : Channel (F.ratio.val^3 • t₀) f₀ g₀ D₀ e q) (hJ : J.comp (g₀.comp e) = 1) :
    let U := bounded ((F.folded (F.rungs (F.dual hV hu) rfl) rfl
      (Frame.array P) (Frame.array S)).form V)
    ∃ d : Chart.Equation U (Fin r → ℝ) (Frame.Solvable.Variables ι r) (Frame.Solvable.Variables ι r),
      d.base = (Frame.functional r U,g₀.comp e,0) ∧
      (∀ x, d.map x = (x.1,x.2.1 - x.1 (spread x.2.1 (powers (1/2) (carry F.long x.2.2))),
        J.comp x.2.1)) ∧
      (∀ v, d.rhs v = (Frame.functional r v,0,1)) ∧ ∀ x, d.last x = x.2.2 := by
  let X := F.rungs (F.dual hV hu) rfl
  let Y := F.folded X rfl (Frame.array P) (Frame.array S)
  have hread : Reads (1/2) (F.ratio.val^3 • t₀) f₀ g₀ D₀ (Frame.functional r (bounded (Y.form V))) := by
    refine Frame.reads Y rfl hV _ _ _ _ (fun n i j => ?_) r
    rw [h₀]
    exact Frame.folded_form X rfl P S (Channel.coefficient (radial K Δ F.ratio.val) f g D)
      (h.rungs hd hV hu) n i j
  have hnorm : ‖(1 : (Fin r → ℝ) →L[ℝ] Fin r → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact le_rfl
  have hs : |(1:ℝ)/2| * ‖(1 : (Fin r → ℝ) →L[ℝ] Fin r → ℝ)‖ < 1 := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [hnorm]
  have hA := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Table.Map (ℕ × ι × ι))
    (F := Update (Fin r → ℝ) (ι → ℝ)) (Frame.functional r) (bounded (Y.form V))
  exact hc.equation (by norm_num : (1:ℝ)/2 ≠ 0) hs F.long_pos hJ hA hread

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
