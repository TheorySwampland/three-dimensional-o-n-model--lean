module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Arm

/-! Use pairs of bounded, measurable tests to express agreement
between a local normal measure and its spherical picture. This
condition allows arbitrary mixtures of paired labels. -/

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

def Fits (M : Model F) (i : Cell n) (ρ : Spacing) (w : Local F' u) (y : Flow.Family) :=
  Bonds w.val y ∧ M.Valid Cell.center σ {i} (realize (Anchor.cell i) ρ y)

def Paired (M : Model F) (a δ : ℝ) (η : Wide) (i : Cell n) (ρ : Spacing)
    (x : Mass F' u) (z : N Graph) : Prop :=
  ∀ L : Table.Map (Local F' u), ∀ R : Table.Map Graph,
    (∀ (w : Local F' u) (y : Flow.Family), Fits M i ρ w y →
      N.eval _ (Calibration.High.atom a η w) L =
        N.eval _ (ratio δ w.val y • M.raw σ (realize (Anchor.cell i) ρ y)) R) →
      N.eval _ x L = N.eval _ z R

namespace Paired

theorem label {w : Local F' u} (h : Fits M i ρ w y) :
    Paired M a δ η i ρ (Calibration.High.atom a η w)
      (ratio δ w.val y • M.raw σ (realize (Anchor.cell i) ρ y)) :=
  fun _ _ hL => hL _ _ h

theorem zero : Paired M a δ η i ρ (0 : Mass F' u) 0 := by
  intro L R _
  rw [map_zero,map_zero]
  rfl

theorem add (h : Paired M a δ η i ρ x z) (h' : Paired M a δ η i ρ x' z') :
    Paired M a δ η i ρ (x+x') (z+z') := by
  intro L R hL
  rw [map_add,map_add,_root_.add_apply,_root_.add_apply,h L R hL,h' L R hL]

theorem smul (c : ℝ) (h : Paired M a δ η i ρ x z) :
    Paired M a δ η i ρ (c • x) (c • z) := by
  intro L R hL
  rw [map_smul,map_smul,_root_.smul_apply,_root_.smul_apply,h L R hL]

theorem sum {ι : Type*} (J : Finset ι) {x : ι → Mass F' u} {z : ι → N Graph}
    (h : ∀ j ∈ J, Paired M a δ η i ρ (x j) (z j)) :
    Paired M a δ η i ρ (∑ j ∈ J, x j) (∑ j ∈ J, z j) := by
  induction J using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero
  | @insert j J hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun k hk => h k (mem_insert_of_mem hk))

theorem supported (h : Paired M a δ η i ρ x z) :
    M.forget Cell.center σ {i} (M.restrict Cell.center σ {i} z) = z := by
  apply N.ext
  intro T
  obtain ⟨R,hR⟩ := Footprint.reduce_test M Cell.center σ i T
  rw [hR,← sub_eq_zero,← map_sub]
  symm
  refine (map_zero (N.eval _ x)).symm.trans ?_
  refine h 0 (R-T) fun w y hy => ?_
  let g : M.Label Cell.center σ {i} := ⟨_,hy.2⟩
  have he : N.eval _ (M.raw σ g.val) (R-T) = 0 := by
    rw [map_sub,← hR,M.restrict_raw _ _ _ g,M.forget_atom,sub_self]
  rw [map_zero,map_smul,_root_.smul_apply]
  exact ((congrArg ((ratio δ w.val y) • ·) he).trans (smul_zero _)).symm

end Paired

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
