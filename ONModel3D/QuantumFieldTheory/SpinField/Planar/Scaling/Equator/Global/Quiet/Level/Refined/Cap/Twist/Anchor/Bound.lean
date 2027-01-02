module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Anchor.Head
import Mathlib.Tactic.Linarith

/-! At the initializing scale all sectors are controlled at
once. No decaying restriction factor is needed for this one mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Anchor

open Set Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Window (head)
open Cap.Survey (value)
open Twist.Subchart (Frame Reads single)
open Blend (Affine Prepared)
open scoped InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {E T O : Set ℂ} {κ a A C : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x z w Ω : H} {B : VonNeumannAlgebra H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {K : Submodule ℂ H} {U : Motion H}

local notation "V" => Survey.value M Ω κ a E T D
local notation "F" => (fun x => head (M ∅) (M E) (M O) M x Ω)

def Estimate (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (G : H → ℝ) (A : ℝ) : Prop :=
  ∀ {x z : Bool → H} (c : Bool → ℝ), (∀ i, Quarter.Pairs u v (x i) (z i) 1) →
    (∀ i, ‖x i‖ = 1) → |∑ i, c i * G (x i)| ≤ A * ‖Signal.total c z‖

theorem Estimate.full {G : H → ℝ} (h : Estimate u v G A)
    (hΩ : ‖Ω‖ = 1) (hA : 0 ≤ A) (g : Lever.Represents u v G z) : ‖z‖ ≤ A := by
  have hl (X : Row.self B) :
      |(⟪z,Row.quarter u v X⟫_ℂ).re| ≤ A * ‖Row.quarter u v X‖ := by
    obtain ⟨x,y,c,hp,hx,hc⟩ := Lever.test u v hΩ X
    have ht := h c hp hx
    rw [Signal.pair c (fun i => g.read _ _ (hp i) (hx i)),hc] at ht
    exact ht
  have hc : IsClosed {x : H | |(⟪z,x⟫_ℂ).re| ≤ A * ‖x‖} :=
    isClosed_le (Complex.continuous_re.comp (continuous_const.inner continuous_id)).abs
      (continuous_const.mul continuous_id.norm)
  have he : |(⟪z,z⟫_ℂ).re| ≤ A * ‖z‖ := by
    refine closure_minimal ?_ hc g.closed
    rintro _ ⟨X,rfl⟩
    exact hl X
  by_cases hz : z = 0
  · rwa [hz,norm_zero]
  rw [show (⟪z,z⟫_ℂ).re = ‖z‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) z,
    abs_of_nonneg (sq_nonneg _),sq] at he
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp he

theorem bound [TopologicalSpace.SeparableSpace H]
    (m : Mesh.Input M Ω) (k : Band.Budget (M O) Ω (M O).commutant (M E) C)
    (g : Band.Gap E O) (he : E.Nonempty) (hc : 0 ≤ C) (hl : M O ≤ B)
    (d : Frame M Ω κ a D E T B) (hf : U Ω = Ω)
    (hb : conjugate U B = B) (hm : ∀ E, conjugate U (M E) = M E)
    (h : Subchart.Reads u v M κ a E T D (M ∅) (M E) (M O) w)
    (ha : 0 ≤ A) (hg : Estimate u v V A) : ‖w‖ ≤ Band.cost C + A := by
  obtain ⟨z,hz,hz'⟩ := edge d u v hf hb hm
  have h₁ := front m k g he hc hl h hz
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le w z).trans h₁)).trans
    (add_le_add le_rfl (hg.full m.unit ha hz'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Anchor
end
