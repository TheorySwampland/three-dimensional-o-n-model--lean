module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template

/-! The same contracting radial step acts on both sides of each sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Stress.Insertion.Radial
open Network.Flow (radial)

variable {B : ℝ}

theorem unit_inv (hB : 1 < B) : UnitRadius B⁻¹ :=
  ⟨inv_pos.mpr (zero_lt_one.trans hB),inv_le_one_of_one_le₀ hB.le⟩

variable (s : Data Q K Δ)
include s

theorem step_pow (hB : 1 < B) (n : ℕ) (x : Hall K Δ) :
    (radial K Δ B ^ n) x = flow (magneticExtension K) Δ (B⁻¹ ^ n) x := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,flow_one s.conformal s.bounded]
    rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change flow _ _ B⁻¹ ((radial K Δ B ^ n) x) = _
    rw [ih,flow_mul s.conformal s.bounded (unit_inv hB)
      (Multiple.Expansion.unit_pow (unit_inv hB) n)]

theorem step_fixed (hB : 1 < B) : radial K Δ B (vacuum K Δ) = vacuum K Δ := by
  let r : Spacing := ⟨_,(unit_inv hB).1⟩
  let R : Spacing := ⟨1,one_pos⟩
  let P : Inner Q 0 r := ⟨_,Law.constant_mem Q 0 _⟩
  have h := nested s 0 (r := r) (R := R) (t := r) (one_mul _).symm (unit_inv hB).2 P
  dsimp only at h
  rw [constant_image s R _ rfl,constant_image s r P rfl] at h
  exact h.symm

theorem cross_power (hB : 1 < B) {r R : Spacing} {n : ℕ}
    (hr : r.val = R.val * (B⁻¹ ^ n)) (P : Inner Q 0 r) (F : Outer s 0 R) :
    ⟪(radial K Δ B ^ n) (inward s 0 r P),outward s 0 R F⟫ =
      ⟪(P : Ambient Q),(F : Ambient Q)⟫ := by
  rw [step_pow s hB]
  have ht := Multiple.Expansion.unit_pow (unit_inv hB) n
  exact (crossed s 0 (t := ⟨_,ht.1⟩) hr ht.2 P F).symm

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
