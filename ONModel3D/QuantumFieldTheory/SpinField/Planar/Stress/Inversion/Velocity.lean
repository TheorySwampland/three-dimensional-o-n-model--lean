module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Limit

/-! An angular energy deficit tending to zero after rescaling, even
only on a null sequence, suffices for primary covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice distinct_pair Permutes)
open Insertion.Radial (axisTime)
open Shear (diameter Direction shellPair)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}


open scoped RealInnerProductSpace
open Shear.Angle (e first Isotropic Antipodal)
open Shear (chordSquare)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Point 2 → E}

theorem shell_deficit (hf : Shear.Angle.Regular F) (hi : Isotropic F) (hp : Antipodal F)
    (hw : ∀ u v : Direction, ⟪F u.val, F v.val⟫ = shellPair K h u.val v.val)
    (u v : Direction) :
    |chordSquare K h u.val v.val - ‖first F (e 0) (e 1)‖ ^ 2 * (1 - (u.val ⬝ᵥ v.val) ^ 2)| ≤
      Shear.Angle.deficit F * Real.pi ^ 3 := by
  have he : chordSquare K h u.val v.val = ‖F v.val - F u.val‖ ^ 2 := by
    rw [chordSquare, ← hw u u, ← hw v v, ← hw v u, ← hw u v, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (F u.val)]
    ring
  rw [he]
  exact directions_chord hf hi hp u.property v.property

/-- Angular data of a family of magnetic diameters in a real Hilbert space. -/
def RealizesShell (K : Kernel 2) (h : ℝ) (F : Point 2 → E) : Prop :=
  Shear.Angle.Regular F ∧ Isotropic F ∧ Antipodal F ∧
    ∀ u v : Direction, ⟪F u.val, F v.val⟫ = shellPair K h u.val v.val

theorem highModes_of_deficit
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} {U : α → Point 2 → E}
    (hr : Tendsto r l (𝓝[>] 0)) (hU : ∀ᶠ j in l, RealizesShell K (r j) (U j))
    (hd : Tendsto (fun j => Shear.Angle.deficit (U j) / (r j) ^ 6) l (𝓝 0)) :
    HighModes K := by
  refine highModes_of_seq hc (a := fun j => ‖first (U j) (e 0) (e 1)‖ ^ 2 / (r j) ^ 6) hr ?_
  intro u v
  have ht := hd.mul_const (Real.pi ^ 3)
  rw [zero_mul] at ht
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht)
  filter_upwards [hU, hr.eventually self_mem_nhdsWithin] with j hj hp
  obtain ⟨hf, hi, hv, hw⟩ := hj
  change 0 < r j at hp
  rw [Function.comp_apply, div_mul_eq_mul_div, ← sub_div, abs_div,
    abs_of_pos (pow_pos hp _), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (shell_deficit hf hi hv hw u v) (by positivity)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
