module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Exterior

/-! Transfer the common potential estimate to any finite carrier displaying the same initial sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Critical Reference PowerSeries Finset WordJet
open Magnetic.Word.Survey (Sheet LocalDensity)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] {q : Letters A}
    {N k r : ℕ} {K : ℝ} {W : Sheet N A → Direction}
    {P : ↥(box N) → Sheet N A → Direction}

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {z : Ω → Sheet N A}

def input (W : Sheet N A → Direction) (P : ↥(box N) → Sheet N A → Direction)
    (z : Ω → Sheet N A) (i : Option ↥(box N)) := term W P i ∘ z

theorem pull (h : LocalDensity q (order k) N r K W P)
    (hp : ∀ x, 0 ≤ p x) (hz : Cross.Push p (entries q (box (4*N))) z) :
    Shield.Potentials univ p univ (input W P z) k (fee k K) := by
  have ht := potentials h
  refine ⟨fun x _ => hp x,?_,ht.one,fun i hi x _ => ht.zero i hi (z x) (mem_univ _),?_⟩
  · have he := hz (fun _ => 1)
    simp only [mul_one] at he
    exact he.trans_le ht.mass
  intro i hi
  exact (hz (fun y => (1 + testNorm k 1 (term W P i y))^(k*(k*4)))).trans_le (ht.moment i hi)

omit [Fintype Ω] in
theorem input_density (h : LocalDensity q k N r K W P) (x : Ω) :
    Shield.density univ (input W P z) x = W (z x) * Shield.density univ P (z x) :=
  density_eq h (z x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
