module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Covariance
public import UniqueCFT.Entropy.Pulse.FrameMotion
import Mathlib.Tactic.Ring

/-! A time-preserving reflection on planar readings induces the rail reflection of the spacetime net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane time position develop plane_develop isOpen_develop)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Modular.Table (translation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {U V : Set Point} {A B : VonNeumannAlgebra H}

open UniqueCFT.Geometry.Pulse (railFrame railFrame_twice isOpen_railFrame)
open UniqueCFT.Entropy.Pulse (RailMotion)
open scoped ComplexConjugate

/-- Reflection in the horizontal axis on time-zero readings. -/
structure Reflection (T : Translation H) (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) where
  op : Motion H
  fixes : op Ω = Ω
  commute : ∀ (s : ℝ) (x : H), op (T.op (slice s 0) x) = T.op (slice s 0) (op x)
  image : ∀ D : Set ℂ, IsOpen D → conjugate op (M D) = M (conj '' D)

theorem reflect_slice (s : ℝ) (z : ℂ) : railFrame 0 (slice s z) = slice s (conj z) := by
  ext <;> simp [slice,railFrame,ofSpaceTime] <;> ring

theorem reflect_section (s : ℝ) (U : Set Point) :
    sectionAt s (railFrame 0 '' U) = conj '' (sectionAt s U) := by
  ext z
  constructor
  · rintro ⟨p,hp,h⟩
    refine ⟨conj z,?_,by simp⟩
    change slice s (conj z) ∈ U
    rw [← reflect_slice,← h,railFrame_twice]
    exact hp
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,reflect_slice s y⟩

variable {Ω : H} (R : Reflection T M Ω)

theorem Reflection.stage_image (s : ℝ) (hu : IsOpen U) :
    conjugate R.op (stage T M s (sectionAt s U)) =
    stage T M s (sectionAt s (railFrame 0 '' U)) := by
  have hc : R.op * translation T (slice s 0) = translation T (slice s 0) * R.op := by
    ext x
    exact R.commute s x
  rw [stage,stage,← conjugate_mul,hc,conjugate_mul,R.image _ (section_open s hu),reflect_section]

theorem Reflection.field_image (hu : IsOpen U) :
    conjugate R.op (field T M U) = field T M (railFrame 0 '' U) := by
  refine le_antisymm (conjugate_field_le.mpr ?_) (field_le.mpr ?_)
  · intro s
    rw [R.stage_image s hu]
    exact stage_le T M s _
  · intro s
    rw [← R.stage_image s hu]
    exact conjugate_mono _ (stage_le T M s _)

def Reflection.rail (hM : Generated M) : RailMotion (openNet (net T hM)) Ω 0 where
  op := R.op
  fixes := R.fixes
  image U hu := by
    change conjugate R.op (field T M (interior U)) = field T M (interior (railFrame 0 '' U))
    rw [hu.interior_eq,(isOpen_railFrame 0 hu).interior_eq,R.field_image hu]

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
