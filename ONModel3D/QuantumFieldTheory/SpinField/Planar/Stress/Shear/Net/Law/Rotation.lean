module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeTable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Weight

/-! A signed permutation of the three spatial axes intertwines the
posterior, with a separate sign for every velocity slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Fixed Matrix

namespace Table

variable {I : Type} {T U : Table I} {μ : FieldLaw 2}
    {θ : Field 2 ≃ᵐ Field 2} {π : Equiv.Perm (Fin 3)} {s : Fin 3 → Bool}

structure Turned (θ : Field 2 ≃ᵐ Field 2) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (T U : Table I) : Prop where
  root : U.root = T.root
  pos : ∀ i, U.pos i = cubeMatrix π s *ᵥ T.pos i
  signal : ∀ i j ω, T.S (i,j) (θ ω) = U.S (i,j) ω
  velocity : ∀ i b j ω, T.V i b j (θ ω) =
    Chain.sign π s b * U.V i (Chain.relabel π b) j ω

theorem Turned.included (h : Turned θ π s T U) (M : ℝ) (n : ℕ) (i : Fin n → I) :
    Grid.Included U.layout M n i ↔ Grid.Included T.layout M n i := by
  have hl : Grid.Cube.Rotated π s T.layout U.layout := by
    refine ⟨h.root,fun j => ?_,?_,?_⟩
    · rw [Grid.Cube.frame_apply]
      exact h.pos j
    · intros; rfl
    · simp [layout]
  exact hl.included M n i

variable [Fintype I]

private theorem relabel_velocity (μ : FieldLaw 2) (U : Table I)
    (y : I × Fin 2 → ℝ) (e : Axis → Axis) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
      mixed μ U.S (fun j a => U.V j (e a)) y n i b =
        mixed μ U.S U.V y n i (e ∘ b) := by
  rintro (_ | (_ | (_ | (_ | n)))) i b <;> rfl

theorem Turned.mixed (h : Turned θ π s T U)
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (y : I × Fin 2 → ℝ) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Posterior.mixed μ T.S T.V y n i b = (∏ j, Chain.sign π s (b j)) *
      Posterior.mixed μ U.S U.V y n i (Chain.relabel π ∘ b) := by
  have he := relabel_mixed (f := Equiv.refl I) (R := T.S) (S := U.S)
    (W := T.V) (V := fun j a => U.V j (Chain.relabel π a)) (y := y) (z := y)
    hθ h.signal (fun _ _ => rfl) h.velocity n i b
  rw [relabel_velocity μ U y (Chain.relabel π) n i b] at he
  exact he

theorem Turned.read (h : Turned θ π s T U)
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (ω : Field 2) :
    T.read μ n i b (θ ω) = (∏ j, Chain.sign π s (b j)) *
      U.read μ n i (Chain.relabel π ∘ b) ω := by
  have he : (fun u => T.S u (θ ω)) = fun u => U.S u ω := funext fun u => h.signal u.1 u.2 ω
  unfold Table.read meanMixed
  rw [he, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => h.mixed hθ _ n i b)

theorem Turned.layer (h : Turned θ π s T U)
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    {n : ℕ} {w v : Weight I} {M d : ℝ}
    (hw : ∀ i : Fin n → I, Grid.Included T.layout M n i → ∀ b,
      w n i b * (∏ j, Chain.sign π s (b j)) = d * v n i (Chain.relabel π ∘ b))
    (ω : Field 2) :
    T.layer μ M w n (θ ω) = d * U.layer μ M v n ω := by
  classical
  unfold Table.layer
  rw [mul_left_comm d]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Grid.Included T.layout M n i
  · rw [ite_eq_left hi, ite_eq_left ((h.included M n i).mpr hi), Finset.mul_sum]
    let e : Equiv.Perm (Fin n → Axis) := Equiv.arrowCongr (Equiv.refl _) (Chain.relabel π)
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h.read hθ,← mul_assoc, hw i hi b,mul_assoc]
    rfl
  · rw [ite_eq_right hi, ite_eq_right (mt (h.included M n i).mp hi), mul_zero]

theorem Turned.rootRead (h : Turned θ π s T U)
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    {w v : Weight I} {M d : ℝ}
    (hw : ∀ n, ∀ i : Fin n → I, Grid.Included T.layout M n i → ∀ b,
      w n i b * (∏ j, Chain.sign π s (b j)) = d * v n i (Chain.relabel π ∘ b))
    (ω : Field 2) :
    T.rootRead μ M w (θ ω) = d * U.rootRead μ M v ω := by
  rw [Table.rootRead,Table.rootRead,h.layer hθ (hw 2),h.layer hθ (hw 3),mul_add]

theorem Turned.affine (h : Turned θ π s T U)
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure) (A : Tensor) (M : ℝ) (ω : Field 2) :
    T.rootRead μ M (Response.Root.affine A T.layout) (θ ω) =
      U.rootRead μ M (Response.Root.affine (cubeMatrix π s * A * (cubeMatrix π s)ᵀ) U.layout) ω := by
  conv_rhs => rw [← one_mul (U.rootRead _ _ _ _)]
  refine h.rootRead hθ (fun n i _ b => ?_) ω
  have hp : U.layout.pos ∘ i = fun j => cubeMatrix π s *ᵥ (T.layout.pos ∘ i) j :=
    funext fun j => h.pos (i j)
  rw [Response.Root.affine,Response.Root.affine,hp,Chain.weight_cubic,one_mul,mul_comm]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
