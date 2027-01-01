module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Sample

/-! Use the unique tested sum at every rooted word and implement the projected shell subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open Module
open scoped Matrix Classical

variable {J : Type} [CommRing J] [Algebra ℝ J]

def sumOf (f : ℕ → J) := if h : ∃ x, Sums f x then h.choose else 0

theorem Sums.eq {a : J} {f : ℕ → J} (h : Sums f a) : sumOf f = a := by
  have hg : ∃ x, Sums f x := ⟨a,h⟩
  rw [sumOf,dite_eq_left hg]
  exact hg.choose_spec.unique h

theorem sumOf_spec [FiniteDimensional ℝ J] {f : ℕ → J}
    (hf : ∀ μ : Dual ℝ J, Summable fun n => μ (f n)) :
    Sums f (sumOf f) := by
  obtain ⟨a,h⟩ := Sums.exists_sum hf
  rwa [h.eq]

namespace Annulus

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {Z : Family → J}
    {I : Family → Point 2 → J} {q m a b : J} {t : Rooted}

theorem masked_sum [FiniteDimensional ℝ J]
    (hh : Integrates F N (F.husk N) (F.shells N) t (lifted I) (fun n => q^n) a)
    (hu : IsUnit q) (hs : Sums (fun n => q^n * Z (F.husk N (t,n))) b) :
    Sums (masked F N Z I q m t) (a - b * m) := by
  refine ((hh.sums (fun n => hu.pow n)).sub (hs.right m)).congr fun n => ?_
  rw [masked,mul_sub,mul_comm m,mul_assoc]
  rfl

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
