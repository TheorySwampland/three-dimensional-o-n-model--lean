module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Word.Frame

/-! # Order and holomorphy along the two shear paths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular

open QFTInfra.Foundation
open Grid (turn)
open Real (exp)

variable {N θ : ℝ} {t j : Fin 3} {n : ℕ} {x : Config 2 n}

/-- The gaps on the full complex shear disk, in the fixed permutation
of the original real table. -/
def Directed (N : ℝ) (t j : Fin 3) (Z : ℂ → Fin n → Position)
    (e : Equiv.Perm (Fin n)) : Prop :=
  ∀ z : ℂ, ‖z‖ < 4 → ∀ i k : Fin n, i < k →
    let T := Z z (e k) - Z z (e i)
    exp (-(2*N^6)) ≤ (T t).re ∧ |(T j).im| ≤ (T t).re / 2 ∧
      ∀ a : Fin 3, a ≠ t → a ≠ j → (T a).im = 0

def initial (N : ℝ) (t j : Fin 3) (x : Config 2 n) (z : ℂ) (i : Fin n) : Position :=
  Seam.moved t j ((((N^4)⁻¹:ℝ):ℂ)*z) (x i)

def rotated (N : ℝ) (h : t ≠ j) (θ : ℝ) (x : Config 2 n) (z : ℂ) (i : Fin n) : Position :=
  Seam.turned h θ (initial N t j x z i)

theorem initial_holo (N : ℝ) (t j : Fin 3) (x : Config 2 n) (i : Fin n) :
    Differentiable ℂ (fun z => initial N t j x z i) :=
  (Seam.moved_holo t j (x i)).comp (differentiable_id.const_mul _)

theorem rotated_holo (N : ℝ) (h : t ≠ j) (θ : ℝ) (x : Config 2 n) (i : Fin n) :
    Differentiable ℂ (fun z => rotated N h θ x z i) :=
  (Seam.turned_holo h θ).comp (initial_holo N t j x i)

theorem initial_real (N : ℝ) (t j : Fin 3) (x : Config 2 n) (a : ℝ) (i : Fin n) (k : Fin 3) :
    initial N t j x a i k = (Shear.slide t j ((N^4)⁻¹*a) (x i) k:ℂ) := by
  rw [initial, ← Complex.ofReal_mul, Seam.moved_real]

theorem rotated_real (N : ℝ) (h : t ≠ j) (θ : ℝ) (x : Config 2 n)
    (a : ℝ) (i : Fin n) (k : Fin 3) :
    rotated N h θ x a i k =
      (Shear.rotate h θ (Shear.slide t j ((N^4)⁻¹*a) ∘ x) i k:ℂ) := by
  rw [rotated, initial, ← Complex.ofReal_mul, Seam.turned_moved_real]
  rfl

theorem initial_directed (h : t ≠ j) (hn : 2000 ≤ N) (hx : Separated t (exp (-(N^6))) x) :
    Directed N t j (initial N t j x) (axisOrder t x) :=
  fun _ hz _ _ hik => Seam.moved_gap h hn hz (time_apart hx hik)

theorem rotated_directed (h : t ≠ j) (hn : 2000 ≤ N) (hx : Separated t (exp (-(N^6))) x)
    (ha : Shear.Regular t j (N^3)⁻¹ (Shear.rotate h θ x)) :
    Directed N t j (rotated N h θ x) (axisOrder t (Shear.rotate h θ x)) := by
  intro z hz i k hik
  let e := axisOrder t (Shear.rotate h θ x)
  have hb := ha (e k) (e i)
  have hmono : Shear.rotate h θ x (e i) t ≤ Shear.rotate h θ x (e k) t :=
    monotone_axisOrder _ _ hik.le
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at hb
  simp only [Shear.rotate, Function.comp_apply, ← Grid.turn_sub, Shear.projection_turn] at hb
  exact Seam.turned_gap h hn hz θ
    (Shear.gap_of_separated j hx (e k) (e i) (e.injective.ne hik.ne.symm)) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Angular
end
