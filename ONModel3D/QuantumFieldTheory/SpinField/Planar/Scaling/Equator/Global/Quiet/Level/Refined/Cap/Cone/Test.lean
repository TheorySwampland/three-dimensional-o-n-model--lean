module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Shrink
public import UniqueCFT.Analysis.Modular.Invariant

/-! The radial preimage needed to read a transported disk is determined by its action on ordinary bounded self-adjoint operators. This avoids an inverse on the whole Hilbert space. -/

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

theorem total (h : ∀ X : Row.self B, ⟪x,Row.quarter u v X⟫_ℂ =
    ⟪y,Row.quarter u v X⟫_ℂ) : x = y := by
  apply Nest.unique (r := u) (t := v)
  intro A hA
  obtain ⟨X,Z,he⟩ := Nest.parts (star_mem hA)
  have hm : (⟨star A,star_mem hA⟩ : B.toStarSubalgebra) = ⟨X.val,X.property.1⟩ +
      Complex.I • (⟨Z.val,Z.property.1⟩ : B.toStarSubalgebra) := Subtype.ext he
  have ht : Quarter.test u v A (π/2) = Nest.map u v ⟨star A,star_mem hA⟩ := by
    change _ = Quarter.test u v (star (star A)) (π/2)
    rw [star_star]
  rw [ht,hm,map_add,map_smul,Nest.on_self,Nest.on_self,inner_add_right,
    inner_smul_right,h,h,inner_add_right,inner_smul_right]

theorem inverse_read (h : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1)
    {L : H →L[ℂ] H}
    (he : ∀ X : Row.self B, ⟪x,L (A₀ r (Row.quarter u v X))⟫_ℂ =
      C • ⟪y,Row.quarter u v X⟫_ℂ) (hy : y ∈ range (A₀ r)) (z : H) :
    ⟪x,L z⟫_ℂ = C • ⟪inverse J l p r y,z⟫_ℂ := by
  have hh : A₀ r (L.adjoint x) = C • y := by
    refine total u v fun X => ?_
    rw [← h.radial_symmetric hr,adjoint_inner_left,he,← Complex.coe_smul C y,
      inner_smul_left,Complex.conj_ofReal,Complex.real_smul]
  have hb : L.adjoint x = C • inverse J l p r y := by
    apply inj h hr
    rw [hh,← Complex.coe_smul C (inverse ..),map_smul,forward hy,Complex.coe_smul]
  rw [← adjoint_inner_left,hb,← Complex.coe_smul C (inverse ..),inner_smul_left,
    Complex.conj_ofReal,Complex.real_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
