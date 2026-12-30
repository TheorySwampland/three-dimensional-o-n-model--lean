module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Resolution
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Magnetic

/-! The real reflection space has a self-dual cone, and each charge projection and
its complement preserve it. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

open Thermal.Exclusion.Detection.Mixing (Order)

omit [CompleteSpace H] in
theorem inner_fixed {x y : H} (hx : C.act x = x) (hy : C.act y = y) :
    (⟪x,y⟫_ℂ).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm,← C.inner_eq x y,hx,hy]

theorem Heated.cone_dual (h : Heated M D P C K m) {x : H} (hx : C.act x = x) :
    x ∈ P ↔ ∀ y ∈ P, 0 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨_,_,⟨B⟩⟩ := h.board
  obtain ⟨f,rfl⟩ := B.E.surjective x
  rw [B.cone,positive_dual]
  constructor
  · intro hf y hy
    obtain ⟨g,rfl⟩ := B.E.surjective y
    rw [B.E.inner_map_map,← inner_conj_symm,Complex.conj_re]
    exact (hf g ((B.cone _).mp hy)).1
  · intro hf g hg
    have hp := (B.cone g).mpr hg
    rw [← B.E.inner_map_map]
    exact ⟨by rw [← inner_conj_symm,Complex.conj_re]; exact hf _ hp,inner_fixed (h.real _ hp) hx⟩

variable (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

theorem value_zero : V 0 = 0 := by rfl

theorem value_sub (x y) : V (x - y) = V x - V y := by rfl

/-- The charge projection in the full complex space. -/
def piece (χ : (F).Charge) : H →L[ℂ] H :=
  (show Charge D P K m from χ).property.1.choose_spec.choose

theorem value_project (χ : (F).Charge) (x : (F).E) :
    V ((F).project χ x) = piece h I hI χ (V x) := by rfl

theorem value_bottom (χ : (F).Charge) :
    Bottom D P K (V ((F).ground χ)) ((F).bottom χ) (piece h I hI χ) :=
  (show Charge D P K m from χ).property.1.choose_spec.choose_spec

theorem ground_killed (χ : (F).Charge) : m (V ((F).ground χ)) = 0 :=
  (show Charge D P K m from χ).property.2

/-- Every charge is a measurable part of the space. -/
theorem fiber_order (χ : (F).Charge) : Order F χ where
  dual x := by
    rw [value_positive, h.cone_dual (value_real h I hI x)]
    constructor
    · exact fun hx z hz => hx _ ((value_positive h I hI z).mp hz)
    · intro hx y hy
      obtain ⟨z,rfl⟩ := value_onto h I hI (h.real _ hy)
      exact hx z ((value_positive h I hI z).mpr hy)
  complement x hx := by
    have hc := value_bottom h I hI χ
    have he : IsStarProjection (piece h I hI χ) := ⟨hc.idem,hc.adjoint⟩
    exact h.projection_keeps (sub_mem (one_mem D) hc.mem) he.one_sub.isIdempotentElem
      he.one_sub.isSelfAdjoint (V x) ((value_positive h I hI x).mp hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
