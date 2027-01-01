module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Closure

/-! A boost need not preserve the unit disk. If the support of an entire compressed path fits, one can evaluate its endpoint on arbitrary norm limits of quarter rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self opposite)
open Cap.Local (response)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Filter Set
open scoped Topology Real InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D M : VonNeumannAlgebra H} {Ω x y z : H} {V : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {F G : H → ℝ}

open UniqueCFT.Geometry.Wedge (conjugate_commutant conjugate_mul conjugate_mono)
open Twist.Price (Actual)
variable {U : Motion H}

variable {J : Set ℝ} {b : ℝ} {W : ℝ → Motion H}

theorem path (hw : W 0 = 1) (hu : U Ω = Ω) (hf : ∀ τ, W τ Ω = Ω)
    (h₀ : 0 ∈ J) (hb : b ∈ J) (hi : ∀ τ ∈ J, conjugate (W τ * U) B ≤ B)
    (hi₀ : conjugate U B ≤ B) (X : self B) :
    ∃ Y : ℝ → self B, Y 0 = send hi₀ X ∧ Y b = send (hi b hb) X ∧
      ∀ τ ∈ J, (Y τ).val Ω = W τ (U (X.val Ω)) := by
  classical
  let Y (τ : ℝ) : self B := if hτ : τ ∈ J then send (hi τ hτ) X else 0
  refine ⟨Y,?_,dite_eq_left hb,fun τ hτ => ?_⟩
  · rw [show Y 0 = _ from dite_eq_left h₀]
    have he : W 0 * U = U := by rw [hw,one_mul]
    apply Subtype.ext
    change (W 0 * U).conjStarAlgEquiv X.val = U.conjStarAlgEquiv X.val
    exact congrArg (fun V : Motion H => V.conjStarAlgEquiv X.val) he
  rw [show Y τ = _ from dite_eq_left hτ]
  have hv : (W τ * U) Ω = Ω := (congrArg (W τ) hu).trans (hf τ)
  exact send_val hv (hi τ hτ) X

theorem path_read (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hw : W 0 = 1) (hu : U Ω = Ω) (hf : ∀ τ, W τ Ω = Ω)
    (h₀ : 0 ∈ J) (hb : b ∈ J) (hi : ∀ τ ∈ J, conjugate (W τ * U) B ≤ B)
    (hi₀ : conjugate U B ≤ B)
    (L : H → ℂ) (hL : Continuous L)
    (he : ∀ (p : H) (Y : ℝ → self B), (∀ τ ∈ J, (Y τ).val Ω = W τ p) →
      ⟪x,Row.quarter u v (Y b)⟫_ℂ = L (Row.quarter u v (Y 0)))
    (hy : y ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure)
    (hv : (W b * U) Ω = Ω) :
    ⟪x,push u v u v hv (hi b hb) y⟫_ℂ = L (push u v u v hu hi₀ y) := by
  let A := push u v u v hv (hi b hb)
  let C := push u v u v hu hi₀
  have hh : IsClosed {z : H | ⟪x,A z⟫_ℂ = L (C z)} :=
    isClosed_eq (continuous_const.inner A.continuous) (hL.comp C.continuous)
  refine closure_minimal ?_ hh hy
  rintro _ ⟨X,rfl⟩
  obtain ⟨Y,hY,hb',h₁⟩ := path hw hu hf h₀ hb hi hi₀ X
  change ⟪x,A (Row.quarter u v X)⟫_ℂ = L (C (Row.quarter u v X))
  unfold A C
  rw [apply_push,apply_push,← hb',← hY]
  exact he _ Y h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry
end
