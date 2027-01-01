module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Bound
public import UniqueCFT.Analysis.Modular.Complement
public import UniqueCFT.Analysis.Modular.Invariant
import Mathlib.Tactic.Linarith

/-! The same preparation estimate holds for both sides of a local algebra. On the commutant the modular parameter runs backwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

open UniqueCFT.Modular (Cyclic unitary standard selfAdjoint_mem unitary_vacuum unitary_add
  standard_commutant motion_complement)
open UniqueCFT.Geometry.Wedge (Motion)
variable (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
local notation "U" => unitary (standard u v)

theorem quarter (hΩ : ‖Ω‖ = 1) (X : Row.self B) (hk : 1 ≤ k)
    (hc : ∀ r : ℝ, |r| ≤ 1 → (U (t+r)).conjStarAlgEquiv X.val ∈ N) :
    Admits N Ω (U t (Row.quarter u v X))
      (exp (Interior.rate*k)*‖X‖) (‖X‖ * exp (-k)) := by
  have hx : X.val Ω ∈ (standard u v).toClosedSubmodule :=
    selfAdjoint_mem X.property.1 X.property.2 Ω
  obtain ⟨n,a,s,hs,ha,he⟩ := interior_at hx hk
  obtain ⟨Y,hY,hn,hy⟩ := finite u v X.val hs ha hc
  refine ⟨Y,hY,hn,?_⟩
  change ‖U t (Quarter.test u v X.val (π/2))-Y Ω‖ ≤ _
  rw [Quarter.test,X.property.2,hy,← map_sub,LinearIsometryEquiv.norm_map]
  have hm : ‖X.val Ω‖ ≤ ‖X‖ := (X.val.le_opNorm Ω).trans_eq (by rw [hΩ,mul_one]; rfl)
  exact he.trans (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)

theorem opposite (hΩ : ‖Ω‖ = 1) (Y : Row.self B.commutant) (hk : 1 ≤ k)
    (hc : ∀ r : ℝ, |r| ≤ 1 → (U (t+r)).conjStarAlgEquiv Y.val ∈ N) :
    Admits N Ω (U t (Row.opposite u v Y))
      (exp (Interior.rate*k)*‖Y‖) (‖Y‖ * exp (-k)) := by
  have w : Cyclic B.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  have hv (s : ℝ) : unitary (standard v w) s = U (-s) := by
    rw [standard_commutant u v w]
    exact LinearIsometryEquiv.ext (motion_complement _ _)
  rw [show U t = unitary (standard v w) (-t) by rw [hv,neg_neg]]
  apply quarter v w hΩ Y hk
  intro r hr
  rw [hv,neg_add,neg_neg]
  exact hc _ (by rwa [abs_neg])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Prepare
end
