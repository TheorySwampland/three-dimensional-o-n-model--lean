module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond

/-! The spectral window space defines a sector with the original one-leg embedding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open MeasureTheory Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (EnergyPoint)
open Margin (realWindows spectralLeg spectralLeg_leg windowOf)
open Projection (Sector windows)
open Projection.Inversion (plane region)

theorem diamond_unit : diamond 1 1 = region := by
  ext x
  change (‖plane x‖ < 1 + x 0 ∧ ‖plane x‖ < 1 - x 0) ↔ |x 0| + ‖plane x‖ < 1
  rw [← lt_sub_iff_add_lt, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {A : JointField 2 Y (Fin 2)} {σ : Measure EnergyPoint} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] Y}
    {D : Set (Point 2)} (hV : Reading.Realizes A V)
    (hm : ∀ f : RealTest, HasCompactSupport ⇑f → MemLp (Reading.read (windowOf f)) 2 σ)
    (hclose : closure (windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)))
    (hs : Standard (realWindows σ D))

def spectralSector : Sector A D (Lp ℂ 2 σ) where
  space := hs.choose
  vector := spectralLeg σ
  embed := V
  apply f hf := spectralLeg_leg hV hm f hf.1
  full := by
    rw [hclose, hs.choose_spec]
    rfl

@[simp] theorem spectralSector_embed : (spectralSector hV hm hclose hs).embed = V := rfl

@[simp] theorem spectralSector_vector : (spectralSector hV hm hclose hs).vector = spectralLeg σ := rfl

@[simp] theorem spectralSector_space :
    (spectralSector hV hm hclose hs).space.toClosedSubmodule = realWindows σ D := hs.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
