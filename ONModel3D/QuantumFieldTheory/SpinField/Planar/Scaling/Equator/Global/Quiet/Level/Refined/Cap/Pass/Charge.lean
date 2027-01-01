module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Decay.Small
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual conditional charge pairs with the centered quarter
vector of the exterior preparation. Its coefficient depends only on
the vacuum price and the interpolation order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass

open Set Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Refined.Blend (fee Growth)
open Section (charge)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {U : Motion H} {Y : H →L[ℂ] H}
    {p : ℂ} {A R s : ℝ} {N S T : Set ℂ} {n : ℕ}

def coefficient (A s : ℝ) := 162 * (Piece.amount A s + 8) * Cap.Projection.budget 31

theorem positive (hA : 0 ≤ A) (s : ℝ) : 0 ≤ coefficient A s := by
  have hb := Cap.Projection.budget_nonneg 31
  unfold coefficient Piece.amount
  positivity

variable [TopologicalSpace.SeparableSpace H]

theorem pair (m : Seamless M) (hΩ : ‖Ω‖ = 1) (hu : U Ω = Ω)
    (hm : ∀ E, conjugate U (M E) = M E) (hA : 0 ≤ A)
    (h : Dyadic.Small n s R N S T) (hs : 0 < s)
    (hp : ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s)
    (g : Growth (M (ball p (100*s))) Ω (M N) (M T) (M S) (Piece.amount A s) 30)
    (u : Cyclic (M (ball p (100*s))) Ω)
    (v : Cyclic (M (ball p (100*s))).commutant Ω) :
    ∃ w : H, ‖w‖ ≤ coefficient A s ∧ ∀ Y ∈ (M (ball p (100*s))).commutant,
      ‖Y Ω‖ = 1 → charge M (Y Ω) Ω N S T = (⟪w,Gap.average u v U Y⟫_ℂ).re := by
  obtain ⟨a,hi,_⟩ := Piece.relation m h hp hs hΩ hΩ
  have hp' : 0 ≤ Piece.amount A s := by unfold Piece.amount; positivity
  obtain ⟨w,hw,_,he⟩ := Row.vector u v (g.affine hΩ a hi) hΩ
    (g.polynomial hΩ hp' hi) (by positivity)
  refine ⟨w,hw,fun Y hy hx => ?_⟩
  have h₀ := he 1 (one_mem _)
  rw [one_apply_eq_self,Gap.start,star_one,one_mul,Scalar.test_one] at h₀
  have hz := signed hy (hm _)
  have hf : Decay.Flip M Ω (Y Ω) (U (Y Ω)) := ⟨U,hu,rfl,hm⟩
  have hv : U.conjStarAlgEquiv Y Ω = U (Y Ω) := by
    change U (Y (U.symm Ω)) = _
    rw [show U.symm Ω = Ω from U.symm_apply_eq.mpr hu.symm]
  have h₁ := (Piece.relation m h hp hs hx hΩ).2.2
  have h₂ := (Piece.relation m h hp hs ((U.norm_map _).trans hx) hΩ).2.2
  rw [hf.charge hx,← hv] at h₂
  rw [Gap.average,inner_sub_right,inner_smul_right,inner_add_right,
    show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹:ℝ):ℂ) by simp,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re,
    ← he Y hy,← he _ hz,← h₀]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass
