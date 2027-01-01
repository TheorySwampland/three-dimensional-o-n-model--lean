module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Vacuum

/-! A compatible support stores a registered total measure. On a
single cell it also carries an ordinary copy in the oriented local
chart. The mixed component is unrestricted apart from its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Finset Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s τ : ℝ} {ρ t : Spacing} {w y : Flow.Family} {n m b : ℕ}

open Footprint (realize)
open Calibration.High
open Network.Flow.Slot (Mass Local)

variable {a : ℝ} {η : Wide} {i : Cell n} {x x' : Mass F' u} {z z' : N Graph}

local notation "σ" => (1/(n:ℝ))

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    {T : Finset (Cell n)} {v : Carrier.Common (Mass F' u)}

open Reflected (project)
open Projection.Carrier (leave packet)


def compatible (M : Model F) (a δ : ℝ) (η : Wide) (ρ : Spacing)
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (T : Finset (Cell n)) : Submodule ℝ (Carrier.Common (Mass F' u)) where
  carrier := {v |
    project M Cell.center σ T (Carrier.total v) = Carrier.total v ∧
      ∀ i, T = {i} → Paired M a δ η (Orientation.choose i) ρ
        (leave S (P T) v).1.1 (Reflected.side i v.1.2)}
  zero_mem' := by
    refine ⟨by rw [map_zero,map_zero],fun i _ => ?_⟩
    rw [map_zero]
    change Paired M a δ η _ ρ (0 : Mass F' u) (Reflected.side i 0)
    rw [map_zero]
    exact Paired.zero
  add_mem' := by
    rintro x y ⟨hx,h₁⟩ ⟨hy,h₂⟩
    refine ⟨by rw [map_add,map_add,hx,hy],fun i hi => ?_⟩
    simp only [map_add,Prod.fst_add,Prod.snd_add]
    exact (h₁ i hi).add (h₂ i hi)
  smul_mem' := by
    rintro c x ⟨hx,h₁⟩
    refine ⟨by rw [map_smul,map_smul,hx],fun i hi => ?_⟩
    simp only [map_smul,Prod.smul_fst,Prod.smul_snd]
    exact (h₁ i hi).smul c

theorem supported_total (hv : v ∈ compatible M a δ η ρ S P T) :
    project M Cell.center σ T (Carrier.total v) = Carrier.total v := hv.1

theorem single (hv : v ∈ compatible M a δ η ρ S P {i}) :
    Paired M a δ η (Orientation.choose i) ρ
      (leave S (P {i}) v).1.1 (Reflected.side i v.1.2) := hv.2 i rfl

theorem enter_single (hv : project M Cell.center σ {i} (Carrier.total v) = Carrier.total v)
    (hp : Paired M a δ η (Orientation.choose i) ρ (leave S (P {i}) v).1.1 (Reflected.side i v.1.2)) :
    v ∈ compatible M a δ η ρ S P {i} := by
  refine ⟨hv,fun j hj => ?_⟩
  rw [← singleton_inj.mp hj]
  exact hp

theorem supported_mixed (hv : v ∈ compatible M a δ η ρ S P {i}) :
    project M Cell.center σ {Orientation.choose i} (Reflected.side i v.2) = Reflected.side i v.2 := by
  have h := (single S P hv).supported
  have he := congrArg (Reflected.side i) (supported_total S P hv)
  rw [← Reflected.side_project] at he
  change project M Cell.center σ {Orientation.choose i} (Reflected.side i (v.1.2+v.2)) =
    Reflected.side i (v.1.2+v.2) at he
  rw [map_add,map_add] at he
  exact add_left_cancel ((congrArg (· + project M Cell.center σ {Orientation.choose i}
    (Reflected.side i v.2)) h).symm.trans he)

theorem packet_mem (x : M.Space n T) :
    packet M Cell.center σ T S (P T) x ∈ compatible M a δ η ρ S P T := by
  refine ⟨?_,fun i _ => ?_⟩
  · rw [Carrier.packet_read,Reflected.project_forget]
  rw [Carrier.packet_clear]
  change Paired M a δ η (Orientation.choose i) ρ (0 : Mass F' u) (Reflected.side i 0)
  rw [map_zero]
  exact Paired.zero

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
