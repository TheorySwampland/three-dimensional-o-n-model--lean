module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick

/-! The physical coefficient for each delay is the transported
template column, including the full marked compensation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


variable [Fintype κ] {u : I → Space} {q : J → Space} {x : I} {y : J}
    {τ : ℝ} (h : Ready M K t) (e : UnitAt F K r ρ) (p : Anchor (u x))
    (d : Arm.Geometry M K) (c : Arm.Conditions M τ)
    (hr : M.radius*r ≤ 1) (hd : dist (u x) (q y) ≤ 2*r)
    (f : Fin F.ends.count → ℝ)

def send (n : ℕ) : (κ → ℝ) →L[ℝ] M.support q r {y} :=
  (Arm.advance c (bridge n e d p hr hd)).comp
    (Ready.column h (start n e) p f)

theorem send_bound (hc : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) (n : ℕ) :
    ‖send h e p d c hr hd f n‖ ≤ Arm.budget M τ n * columnCost M t K C :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (Arm.bound ..) (Ready.column_bound h (start n e) p f hc hf)
      (norm_nonneg _) (Arm.budget_pos M c.pos n).le)

theorem send_value (n : ℕ) (v : κ → ℝ) :
    send h e p d c hr hd f n v =
      ∑ i, v i • ∑ j, F.ends.right i j • f j • τ^(n+1) •
        M.atom (Arm.target (bridge n e d p hr hd) (Ready.sample h (start n e) p j)) := by
  rw [send,ContinuousLinearMap.comp_apply,Ready.column_apply]
  simp only [map_sum,map_smul,Arm.advance_atom]

def write (n : ℕ) : (κ → ℝ) →L[ℝ] N Graph :=
  (M.forget q r {y}).comp (send h e p d c hr hd f n)

theorem write_bound (hc : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) (n : ℕ) :
    ‖write h e p d c hr hd f n‖ ≤ Arm.budget M τ n * columnCost M t K C :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (M.forget_bound _ _ _)).trans
      (send_bound h e p d c hr hd f hc hf n))

theorem write_value (n : ℕ) (v : κ → ℝ) :
    write h e p d c hr hd f n v =
      ∑ i, v i • ∑ j, F.ends.right i j • f j • τ^(n+1) •
        M.raw r (Arm.grow (u x) p
          (Arm.firstRadius F (subscale F r n) K (subscale_pos F e.scale n) d.pos) n
          (image p (earlier F ρ n) t (F.ends.inner j))) := by
  rw [write,ContinuousLinearMap.comp_apply,send_value]
  simp only [map_sum,map_smul,Model.forget_atom]
  rfl

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
