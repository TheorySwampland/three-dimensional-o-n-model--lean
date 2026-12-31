module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Bend.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slot.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The special Ward identity as a matrix coefficient of the
lowering operator. This works for each degree separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter Set
open Equator.Peak.Wall.Width (output)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open WallFilter (Levels layer)
open WallFilter.Ray (lower raise bend)
open WallFilter.Cone (Rate dual fall)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

open Selection.Threshold (Fiber)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Stress.WardFlux (specialField)
open WallFilter.Cone (Branch)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {u : Ultrafilter ℕ} {F : Fiber} [CompleteSpace F.E] (E : Radial.Forecast.Experiment u F H)
    {D R e : ℝ} {x y : H} {n : ℕ}
    (hs : Levels (unitRadial E.J E.l E.p)) (hp : Branch E.p)

local notation "P₀" => WallFilter.Ray.plane E.J E.l E.p
local notation "Q₀" => unitRadial E.J E.l E.p
local notation "W₀" => bend E.J E.l E.p 1
local notation "F₀" => fall E.J E.l E.p
local notation "η₀" => (Fin.elim0 : Fin 0 → Mark)

include hs hp

theorem paired (hR : 0 < R) (hb : 256*E.b < R)
    (hl : Label E.C E.N E.j E.J E.l E.p E.X n x) (hg : E.GeneratorLaw R D)
    (hy : y ∈ layer Q₀ e) :
    charge (E.response R η₀ 0 (P₀ R y)) (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1) (enlarge D) =
      (R^n)⁻¹ * (R * (⟪W₀ (F₀ x),W₀ y⟫_ℂ).re) := by
  let w := R • P₀ R (tangent E.J E.l E.p y)
  have hd := plane_derivative E.heats hs hR hy
  obtain ⟨c,hc,z,hz⟩ := prepared E.heats hR hy
  rw [hz] at hd
  have hv := hg (R/4) (by positivity) c hc z (-w) (by rw [map_neg,neg_neg]; exact hd)
  rw [← hz,E.empty hb _ _ (hl.read R hR),inner_neg_right,Complex.neg_re,← sub_eq_add_neg] at hv
  refine (sub_eq_zero.mp hv).trans ?_
  rw [output_smul]
  change (⟪(R^n)⁻¹ • P₀ R x,R • P₀ R (tangent E.J E.l E.p y)⟫_ℂ).re = _
  rw [inner_smul_left_eq_smul,inner_smul_right_eq_smul,plane_pair E.heats hs hp hl.mem_layer hy]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem self_test (hb : 256*E.b < 1)
    (hl : Label E.C E.N E.j E.J E.l E.p E.X 3 x) (hg : E.GeneratorLaw 1 D)
    (hzero : charge (E.response 1 η₀ 0 (output E.J E.l E.p 1 x))
      (fun z => specialField z 2) (enlarge D) = 0) :
    (⟪W₀ (F₀ x),W₀ x⟫_ℂ).re = 0 := by
  have h := paired E hs hp one_pos hb hl hg hl.mem_layer
  have he : Thermal.Exclusion.Delete.Exterior.Shell.velocity 1 = fun z => specialField z 2 := by funext z; simp [Thermal.Exclusion.Delete.Exterior.Shell.velocity]
  rw [WallFilter.Ray.plane_apply,he,hzero,one_pow,inv_one,one_mul,one_mul] at h
  exact h.symm

theorem vanishing (hD : 32*E.b < D) (hR : 2^14*D < R)
    (hl : Label E.C E.N E.j E.J E.l E.p E.X n x) (hg : E.GeneratorLaw R D)
    (hf : F₀ x = 0) (y : H) :
    charge (E.response R η₀ 0 y) (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1) (enlarge D) = 0 := by
  have h₁ : 0 < R := by linarith only [E.positive,hD,hR]
  have h₂ : 256*E.b < R := by linarith only [E.positive,hD,hR]
  have hv := (Thermal.Exclusion.Delete.Exterior.Shell.Flow.velocity_smooth 1).continuous
  refine total E.heats hs R (E.realCharge hD hR hv) (fun e z hz => ?_) y
  change charge (E.response R η₀ 0 (P₀ R z)) (Thermal.Exclusion.Delete.Exterior.Shell.velocity 1) (enlarge D) = 0
  rw [paired E hs hp h₁ h₂ hl hg hz,hf,map_zero,inner_zero_left]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
