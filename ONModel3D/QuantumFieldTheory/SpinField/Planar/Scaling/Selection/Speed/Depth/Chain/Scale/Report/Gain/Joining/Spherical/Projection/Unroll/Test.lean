module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Scan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed

/-! The scan in a fixed row of the finite rod is a bounded
measurable test on the original, unconditioned spherical measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Letter.Period.Magnetic.Initial (Tested)

variable [Fintype κ] {H : ℝ} (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)
    (δ : ℝ)

def sampled (i : ℕ) : N Graph →L[ℝ] κ → ℝ :=
  (τ⁻¹)^(i+1) • ((BoundedContinuousFunction.evalCLM ℝ ((i:ℤ)+1)).comp (h.scan x q δ))

theorem sampled_apply (i : ℕ) (z : N Graph) :
    sampled h x q δ i z = (τ⁻¹)^(i+1) • h.scan x q δ z (↑i+1) := rfl

omit [Fintype κ] in
private theorem row_test {I : Type} {u : I → Space} {x : I} {s v₀ : ℝ} {a : Spacing}
    (c : Arm.Conditions M τ) (e : Arm.Step M (u x) (u x) s v₀ a m)
    (b₀ : Patch.Ready M K t) (hk : K = 4*M.radius)
    {ρ : Spacing} (r : Patch.UnitAt F K v₀ ρ) (z : Anchor (u x))
    (L : Patch.Local M u x v₀ H) (k : κ) :
    Tested (fun y => Patch.matrix b₀ hk r z L δ
      (Arm.applyTo (u := u) (q := u) (x := x) (y := x) c e y) k) := by
  let f := Arm.applyTo (u := u) (q := u) (x := x) (y := x) c e
  change Tested (fun y => Patch.row b₀ hk r z L δ k (f y))
  simp only [Patch.row,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  refine Tested.sum _ (P := fun i y => (F.ends.left k i * Patch.correction F t δ i) *
    Patch.read b₀ hk r z i L (f y)) fun i => ?_
  refine Tested.mul ?_ _
  change Tested (fun y => N.eval _ (f y) (Patch.table b₀ hk r z i L))
  simp only [f,Arm.applyTo,ContinuousLinearMap.comp_apply,Arm.advance,Model.restrict,N.eval_push]
  exact ⟨_,fun _ => rfl⟩

theorem sampled_test {i : ℕ} (hi : i ≤ m) (k : κ) :
    Tested (fun z => sampled h x q δ i z k) := by
  let d := h.scale.rod h.geometry h.steps h.pos
  let s := h.scale.small h.steps h.pos
  let u := h.scale.guard h.steps h.pos
  let r : Fin (m+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  let Y := Patch.scan h.ready h.size (Anchor.cell x) q d u s δ
  have he (z : N Graph) :
      h.scan x q δ z ((i:ℤ)+1) = d.input (Anchor.cell x) h.price Y r z :=
    Arm.readings_at _ z r
  simp only [sampled_apply,he,Pi.smul_apply,smul_eq_mul]
  exact (row_test δ h.price (d.stage (Anchor.cell x) r) h.ready h.size (d.unitAt r s)
    (Anchor.cell x) (q.atLevel d u r) k).mul _

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
