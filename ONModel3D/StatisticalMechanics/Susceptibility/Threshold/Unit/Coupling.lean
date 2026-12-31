module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip.Ground

/-! The record's unit vector has the sign of the magnetic pairing.
The spin trace contributes two equal colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress.Insertion.Radial (Good)
open NonGaussian (betaChi)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Dose.Leg (Geometry Magnetic)
open Dose.Neutral.Dipole (base plain)
open Dose.Recovery (candidate)
open scoped InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {ν : Bond.State} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2}

theorem fixed (g : Geometry K Δ) (e : ℝ) (i : Fin 3) :
    Dose.Leg.flip K Δ i (epsilon g e) = epsilon g e := by
  rw [epsilon,map_smul,Uniqueness.Rank.Radial.Angular.flip_ground g i e]

def Coupled (K : Kernel 2) (Δ e : ℝ) (x : Magnetic K Δ) : Prop :=
  0 < ⟪x,base K Δ⟫_ℝ ∧ Infrared.Wedge.DipoleLaw K Δ e x ∧
    ∀ z : Config 2 2, Good z →
      ⟪x,plain K Δ z⟫_ℝ = 2 * ⟪x,base K Δ⟫_ℝ * radius (z 0 - z 1)^(e-2*Δ)

theorem coupling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (g : Geometry (normalizedKernel Q) (dimension f Q)) :
    Coupled (normalizedKernel Q) (dimension f Q) (candidate f Q) (epsilon g (candidate f Q)) := by
  obtain ⟨_,r,hr,_,y,hy,_,_,_,_,_,_,_,_,hpos,hcoef,hdip⟩ := Primary.primary hν hS hf hQ
  suffices ∀ g' : Geometry r.K (dimension f Q),
      Coupled r.K (dimension f Q) (candidate f Q) (epsilon g' (candidate f Q)) by
    rw [hr] at this
    exact this g
  intro g'
  rw [visible hy g']
  refine ⟨hpos.trans_eq hcoef.symm,hdip,fun z hz => ?_⟩
  rw [hcoef]
  exact hy.trace g' hz

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
