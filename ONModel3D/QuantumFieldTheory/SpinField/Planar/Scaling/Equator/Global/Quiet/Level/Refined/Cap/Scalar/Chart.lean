module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Frame

/-! Compare tests on nested physical disks using their own
angular charts. The pulled-back smaller test is a contraction
in the fixed base chart, even in the presence of other sectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Filter Real Set MeasureTheory
open Planar.Recovery.Plane (space vacuum)
open Level.Even.Sign (antipode)
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion)
open ContinuousLinearMap
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c Δ : ℝ} {k : Keeps Q antipode} {d : Law Q c Δ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω : H} {U : Motion H} {S : Set H}
    {A : H →L[ℂ] H}

structure Chart (M : VonNeumannAlgebra H) (Ω : H) (U : Motion H) (S : Set H)
    (d : Law Q c Δ) (k : Keeps Q antipode) where
  embed : space Q →ₗᵢ[ℂ] H
  cyclic : Cyclic M Ω
  dual : Cyclic M.commutant Ω
  unit : embed (Planar.Recovery.Plane.vacuum Q) = Ω
  sector : generators embed c = S
  angular : AngleReach embed (standard cyclic dual) d.tilts
  sign : ∀ a : Test Q c, U (embed a.wave) = embed (k.act a.wave)

namespace Chart

variable (p : Chart M Ω U S d k) (r : Chart N Ω U S d k)

def back (A : H →L[ℂ] H) :=
  p.embed (adjoint r.embed.toContinuousLinearMap (Quarter.test r.cyclic r.dual A (π/2)))

theorem contract (hΩ : ‖Ω‖ = 1) (ha : A ∈ N) (hn : ‖A‖ ≤ 1) : ‖p.back r A‖ ≤ 1 := by
  let L := r.embed.toContinuousLinearMap
  have he : ‖L‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z => ?_
    exact (r.embed.norm_map _).trans_le (by rw [one_mul])
  rw [back,p.embed.norm_map]
  exact ((adjoint L).le_of_opNorm_le (by rwa [LinearIsometryEquiv.norm_map] : ‖adjoint L‖ ≤ 1) _).trans
    (by rw [one_mul]; exact Gap.test_le r.cyclic r.dual hΩ ha hn)

theorem match_test (ha : A ∈ N) (hi : N ≤ M) (a b : Test Q c)
    (hg : a.Good (π/2)) (hf : b.Good (π/2))
    (he : p.embed (part k (a.turn d.tilts hg).wave) =
      r.embed (part k (b.turn d.tilts hf).wave)) :
    ⟪Quarter.test p.cyclic p.dual A (π/2),p.embed (part k a.wave)⟫_ℂ =
    ⟪p.back r A,p.embed (part k b.wave)⟫_ℂ := by
  rw [back,p.embed.inner_map_map,adjoint_inner_left,part_quarter k a p.angular p.unit (hi ha) hg,he]
  exact (part_quarter k b r.angular r.unit ha hf).symm

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
