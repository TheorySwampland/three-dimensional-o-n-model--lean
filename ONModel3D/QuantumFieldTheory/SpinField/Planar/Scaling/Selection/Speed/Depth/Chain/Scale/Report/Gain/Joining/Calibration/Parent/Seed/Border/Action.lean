module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Border

/-! Extend an orthogonal action to the calibrated coordinates by the actual signed permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Finset Network Network.Flow
open Slot (Block)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] {m : ℕ}
    {T : Block κ} {π : Equiv.Perm (Fin m)} {σ : Fin m → ℝ}

def Orthogonal (T : Block κ) : Prop :=
  ∀ x y, ∑ i, T x i * T y i = ∑ i, x i * y i

def Covariant (T : Block κ) (π : Equiv.Perm (Fin m)) (σ : Fin m → ℝ)
    (C : Fin m → κ → ℝ) : Prop :=
  ∀ j, T (C j) = σ j • C (π j)

def times (A : κ × κ → ℝ) (y : κ → ℝ) (i : κ) := ∑ j, A (i,j) * y j

def Crosses (T : Block κ) (A : κ × κ → ℝ) : Prop :=
  ∀ x, T (times A x) = times A (T x)

def outside (T : Block κ) (π : Equiv.Perm (Fin m)) (σ : Fin m → ℝ) :
    Block (κ ⊕ Fin m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => Sum.elim (T (fun i => y (.inl i)))
      (fun j => σ (π.symm j) * y (.inr (π.symm j)))
    map_add' := by
      intro x y
      funext i
      cases i with
      | inl k => exact congrFun (map_add T (fun i => x (.inl i)) (fun i => y (.inl i))) k
      | inr k => exact mul_add _ _ _
    map_smul' := by
      intro c x
      funext i
      cases i with
      | inl k => exact congrFun (map_smul T c (fun i => x (.inl i))) k
      | inr k => exact mul_left_comm _ _ _ }

theorem outside_left (y : (κ ⊕ Fin m) → ℝ) (i : κ) :
    outside T π σ y (.inl i) = T (fun j => y (.inl j)) i := rfl

theorem outside_right (y : (κ ⊕ Fin m) → ℝ) (i : Fin m) :
    outside T π σ y (.inr (π i)) = σ i * y (.inr i) := by
  change σ (π.symm (π i)) * y (.inr (π.symm (π i))) = _
  rw [Equiv.symm_apply_apply]

theorem lower {N : Fin m → κ → ℝ} (ho : Orthogonal T) (hs : ∀ j, σ j * σ j = 1)
    (hN : Covariant T π σ N) (x : κ → ℝ) (b : Fin m) :
    (∑ i, N (π b) i * T x i) = σ b * ∑ i, N b i * x i := by
  rw [← ho (N b) x,mul_sum,hN b]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,← mul_assoc,hs,one_mul]

theorem upper {C : Fin m → κ → ℝ} (hC : Covariant T π σ C)
    (y : (κ ⊕ Fin m) → ℝ) (i : κ) :
    T (fun k => ∑ a, C a k * y (.inr a)) i =
      ∑ b, C b i * outside T π σ y (.inr b) := by
  rw [apply_eq_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv π _ _ fun a => ?_
  have hh := congrFun (hC a) i
  rw [apply_eq_sum,Pi.smul_apply,smul_eq_mul] at hh
  rw [outside_right,← mul_assoc,mul_comm (C (π a) i),← hh,sum_mul]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
