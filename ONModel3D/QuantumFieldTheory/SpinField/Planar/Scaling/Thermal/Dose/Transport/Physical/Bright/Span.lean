module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Order

/-! Real vectors obtained from positive contractions in the disk already
span a dense real subspace after applying the quarter modular power. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}


open UniqueCFT.Modular (standard)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Quarter

theorem Heated.cone_scale (h : Heated M D P C K m) {c : ℝ} (hc : 0 ≤ c) {x : H} (hx : x ∈ P) :
    (c : ℂ) • x ∈ P := by
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  obtain ⟨y,rfl⟩ := B.E.surjective x
  rw [← map_smul,B.cone]
  exact Planar.Recovery.Plane.Arm.Collar.positive_smul hc ((B.cone y).mp hx)

variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

theorem Bright.Generates.span {A : VonNeumannAlgebra H} (hg : Bright.Generates A P)
    (k : StandardAt A Ω) (S : Set (F).E)
    (hs : ∀ T ∈ A, ‖T‖ ≤ 1 → (∀ x ∈ P, T x ∈ P) →
      ∃ z ∈ S, V z = atMid (standard k.1 k.2) (T Ω)) (x : (F).E) :
    x ∈ (Submodule.span ℝ S).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun b hb => ?_
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  have hz : V b = 0 := by
    refine hg.mid_total B k fun T ht hp => ?_
    let c := (‖T‖ + 1)⁻¹
    have hc : 0 < c := inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
    have ht' : (c:ℂ) • T ∈ A := A.toStarSubalgebra.smul_mem ht _
    have hn : ‖(c:ℂ) • T‖ ≤ 1 := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
      exact inv_mul_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (add_nonneg (norm_nonneg _) zero_le_one)
    obtain ⟨z,hsz,he⟩ := hs _ ht' hn (fun y hy => h.cone_scale hc.le (hp y hy))
    have hi : ⟪V b,V z⟫_ℂ = 0 := by
      refine Complex.ext ?_ (inner_fixed (value_real h I hI b) (value_real h I hI z))
      rw [← value_inner]
      exact (Submodule.mem_orthogonal' _ _).mp hb _ (Submodule.subset_span hsz)
    rw [he,smul_apply,mid_smul (UniqueCFT.Modular.local_graph k.1 k.2 ht),inner_smul_right] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
  rw [value_inner,hz,inner_zero_left,Complex.zero_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
