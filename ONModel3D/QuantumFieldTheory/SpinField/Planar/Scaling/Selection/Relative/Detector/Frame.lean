module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Kernel
import Mathlib.Tactic.Ring

/-! Realize a bilinear form by marking twice in the same finite
word. The first mark divides by that atom's probability. The second
is the requested form evaluated on two detector rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Detector

open Module
open scoped Classical

variable {A ι E R : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) (D : Reference.Detector A E) [CommRing R] [Algebra ℝ R]

def row (R : Type) [CommRing R] [Algebra ℝ R] (v : ↥D.sites → A) (i : ι) :=
  algebraMap ℝ R (b.repr (D.test v) i)

theorem expand (x : Pattern A → R) :
    column b D R x = ∑ v, x ⟨D.sites,v⟩ • row b D R v := by
  funext i
  simp only [column_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row]

variable (B : (ι → R) →ₗ[R] (ι → R) →ₗ[R] R) (g : (↥D.sites → A) → R)

abbrev marks : Kernel A R where
  input := D.sites
  joint := D.sites
  left v y := if y = v then g v else 0
  right v y := B (row b D R v) (row b D R y)

theorem left (x : Pattern A → R) (v : ↥D.sites → A) :
    testColumn D.sites ((marks b D B g).left v) x = g v * x ⟨D.sites,v⟩ := by
  simp [testColumn_apply,ite_mul]

theorem right (x : Pattern A → R) (v : ↥D.sites → A) :
    testColumn D.sites ((marks b D B g).right v) x = B (row b D R v) (column b D R x) := by
  rw [testColumn_apply,expand,map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]

theorem paired (p : Pattern A → R) (hg : ∀ v, p ⟨D.sites,v⟩ * g v = 1)
    (x y : Pattern A → R) :
    (marks b D B g).pair p x y =
      B (column b D R x) (column b D R y) + B (column b D R y) (column b D R x) := by
  have he (u v : Pattern A → R) :
      B (column b D R u) (column b D R v) =
        ∑ z, u ⟨D.sites,z⟩ * B (row b D R z) (column b D R v) := by
    rw [expand b D u,map_sum,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [Kernel.pair_apply,he,he y x,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  change p ⟨D.sites,v⟩ * (testColumn D.sites ((marks b D B g).left v) x *
    testColumn D.sites ((marks b D B g).right v) y +
    testColumn D.sites ((marks b D B g).right v) x *
    testColumn D.sites ((marks b D B g).left v) y) = _
  rw [left,left,right,right]
  generalize B (row b D R v) (column b D R y) = u
  generalize B (row b D R v) (column b D R x) = w
  calc
    _ = p ⟨D.sites,v⟩ * g v * (x ⟨D.sites,v⟩ * u + y ⟨D.sites,v⟩ * w) := by ring
    _ = _ := by rw [hg,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Detector
end
