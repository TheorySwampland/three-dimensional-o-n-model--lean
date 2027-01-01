module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Coherent

/-! A raw mixed packet and the true empty physical column are
compatible on every support. This includes the state subtracted by
the pressure vacuum gauge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration (Model)
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Mark (negative)
open Mark.Orbit (push polarity)
open Slot (Mass Local)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u a δ : ℝ} {η : Wide} {ρ : Spacing}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {i : Cell n} {T : Finset (Cell n)}
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)

local notation "σ" => (1/(n:ℝ))
local notation "W" => Carrier.Common (Mass F' u)

open Letter.Period.Magnetic
open Footprint (realize)

theorem empty_graph (z : Anchor i.center) (ρ : Spacing) :
    realize z ρ Placement.empty = Registration.vacuum := by
  apply Graph.code.injective
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun j => Fin.elim0 j)
    (Subtype.ext (funext fun j => Fin.elim0 j))))

theorem paired_empty : Paired M a δ η i ρ
    (Report.vacuum F' u η) (M.raw σ Registration.vacuum) := by
  let w : Local F' u := ⟨Placement.empty,Placement.valid_empty F' u⟩
  have he : realize (Anchor.cell i) ρ w.val = Registration.vacuum :=
    empty_graph (i := i) _ _
  have hc : count w.val.2 = 0 := Finset.sum_eq_zero fun j _ => Fin.elim0 j
  have hf : Fits M i ρ w w.val :=
    ⟨same _,by rw [he]; exact M.vacuum_valid _ _ _⟩
  have h := Paired.label (a := a) (δ := δ) (η := η) hf
  rw [Calibration.High.atom_unmarked _ _ _ hc,same_ratio,one_smul,he] at h
  exact h

theorem empty_mem :
    empty M F' u η n ∈ compatible M a δ η ρ S P T := by
  refine ⟨?_,fun j _ => ?_⟩
  · rw [empty_total]
    exact Reflected.project_raw (M.vacuum_valid ..)
  have hv : (Carrier.leave S (P T) (empty M F' u η n)).1.1 = Report.vacuum F' u η := by
    change Report.vacuum F' u η + (-(S.comp (P T))) 0 = _
    rw [map_zero,add_zero]
  rw [hv]
  change Paired M _ _ _ _ _ _ (Reflected.side j (M.raw σ Registration.vacuum))
  unfold Reflected.side
  split
  · exact paired_empty
  change Paired M _ _ _ _ _ _ (Reflected.reflect (M.raw σ Registration.vacuum))
  rw [Reflected.raw,mirror_vacuum]
  exact paired_empty

open Pressure.Cost

theorem packets {b : ℕ} {A c D B : ℝ} {ha : 0 ≤ A}
    (w : Stage M (Mass F' u) U n b ha c D B) :
    w.Packets (compatible M a δ η ρ w.S w.P) :=
  fun _ x => packet_mem w.S w.P x

theorem centered {v : W} (h : v ∈ compatible M a δ η ρ S P T) (c : ℝ) :
    v - c • empty M F' u η n ∈ compatible M a δ η ρ S P T :=
  Submodule.sub_mem _ h (Submodule.smul_mem _ _ (empty_mem S P))

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
