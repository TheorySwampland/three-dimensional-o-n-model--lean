module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Test

/-! Transport a disk coefficient through a modular orbit. Contracting once inside the test first leaves the ordinary time action on a bounded operator, where the primary transformation law is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone

open Filter Set Real
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open Thermal.Dose.Transport.Physical (Heats radial)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : VonNeumannAlgebra H} {Ω x y z : H} {U : Motion H} {r t d C : ℝ}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
local notation "A₀" => radial J l p
local notation "U₀" => unitary (standard u v)

variable {W : Motion H}

theorem modular (t : ℝ) (X : Row.self B) :
    (Carry.move (automorphism u v t) X).val Ω = U₀ t (X.val Ω) := by
  change U₀ t (X.val ((U₀ t).symm Ω)) = _
  rw [show (U₀ t).symm Ω = Ω from unitary_vacuum u v (-t)]

theorem pull (t : ℝ) (x y : H) : ⟪x,U₀ t y⟫_ℂ = ⟪U₀ (-t) x,y⟫_ℂ := by
  rw [← (U₀ t).inner_map_map (U₀ (-t) x) y]
  change _ = ⟪(U₀ t) ((U₀ t).symm x),U₀ t y⟫_ℂ
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem on_quarter (q : Reading B Ω J l p) (h : Heats J l p)
    (hr : r ∈ Ioc (0:ℝ) 1)
    (hs : l (log r) Ω = Ω) (hi : conjugate (l (log r)) B ≤ B)
    (hu : U Ω = Ω) (hm : conjugate U B ≤ B)
    (hw : U * l (log r) = W * U₀ t)
    (he : ∀ X Y : Row.self B, W (X.val Ω) = Y.val Ω →
      ⟪x,Row.quarter u v Y⟫_ℂ = C • ⟪x,Row.quarter u v X⟫_ℂ)
    (X : Row.self B) :
    ⟪x,Carry.push u v u v hu hm (A₀ r (Row.quarter u v X))⟫_ℂ =
      C • ⟪U₀ (-t) x,Row.quarter u v X⟫_ℂ := by
  have h₁ := Carry.send_val hs hi X
  have hh : Row.quarter u v (Carry.send hi X) = A₀ r (Row.quarter u v X) :=
    Filtered.shrink h q hr _ _ h₁
  have h₂ : W ((Carry.move (automorphism u v t) X).val Ω) =
      (Carry.send hm (Carry.send hi X)).val Ω := by
    rw [modular,Carry.send_val hu hm,h₁]
    exact congrArg (fun V : Motion H => V (X.val Ω)) hw.symm
  rw [← hh,Carry.apply_push,he _ _ h₂,← Carry.move_quarter u v u v _ (unitary_vacuum u v t),
    pull]

theorem orbit (q : Reading B Ω J l p) (h : Heats J l p)
    (hr : r ∈ Ioc (0:ℝ) 1)
    (hs : l (log r) Ω = Ω) (hi : conjugate (l (log r)) B ≤ B)
    (hu : U Ω = Ω) (hm : conjugate U B ≤ B)
    (hw : U * l (log r) = W * U₀ t)
    (he : ∀ X Y : Row.self B, W (X.val Ω) = Y.val Ω →
      ⟪x,Row.quarter u v Y⟫_ℂ = C • ⟪x,Row.quarter u v X⟫_ℂ)
    (hx : U₀ (-t) x ∈ range (A₀ r)) (z : H) :
    ⟪x,Carry.push u v u v hu hm z⟫_ℂ =
      C • ⟪inverse J l p r (U₀ (-t) x),z⟫_ℂ :=
  inverse_read u v h hr (on_quarter u v q h hr hs hi hu hm hw he) hx z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
