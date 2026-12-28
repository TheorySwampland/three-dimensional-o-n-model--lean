module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Definition

/-! Removing the outer root sets all of its original radii to zero.
The pinned observation is then bounded by its ordinary counterpart,
while each ordinary row term is bounded by the row before removal. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian.Bridge (response response_one Graph)
open NonGaussian.Bridge.Chain.Signed (environment environment_weaken)
open Thermal.Length.Weak (fixed_merged response_eq_fixed)
open Thermal.Length.Weak.Exterior (project)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open XY (fourier angleWeight)

variable {V : Type} [DecidableEq V] (A : Finset V) {q : Option V → ℝ}

def mute (V : Type) [DecidableEq V] : Option V → ℝ :=
  Function.update 1 none 0

theorem mute_le : mute V ≤ 1 := by
  rintro (_|x) <;> simp [mute]

def pull (A : Finset V) (q : Option V → ℝ) : V → ℝ := (q * mute V) ∘ oneRoot A

@[simp] theorem pull_off {x : V} (hx : x ∉ A) : pull A q x = q (some x) := by
  simp [pull,mute,oneRoot,hx]

@[simp] theorem pull_on {x : V} (hx : x ∈ A) : pull A q x = 0 := by
  simp [pull,mute,oneRoot,hx]

theorem pull_le (hq : 0 ≤ q) : pull A q ≤ q ∘ oneRoot A :=
  fun _ => mul_le_of_le_one_right (hq _) (mute_le _)

variable {E : Type} [Fintype E] [Fintype V] (g : NonGaussian.Bridge.Graph V E)

omit [Fintype V] [Fintype E] in
theorem clear_root (hq : 0 ≤ q) :
    environment (environment (identify g (oneRoot A)) q) (mute V) =
      identify (environment g (pull A q)) (oneRoot A) := by
  have he := environment_weaken (identify g (oneRoot A)) (r := mute V) hq
  unfold environment at he ⊢
  simp only [he]
  rfl

theorem pin_void (S : Finset V) {x : V} (hx : x ∉ A) :
    fixed (environment g (pull A q)) x (S ∪ A) = fixed (environment g (pull A q)) x S := by
  let D := environment g (pull A q)
  let B := identify D (oneRoot (S ∪ A))
  let C := identify D (oneRoot S)
  have hu (z : V) (hz : z ∉ A) : oneRoot (S ∪ A) z = oneRoot S z := by
    simp [oneRoot,hz]
  have he : angleWeight B.charge D.coupling 1 = angleWeight C.charge D.coupling 1 := by
    funext z
    rw [angleWeight,angleWeight]
    refine congrArg Real.exp (sum_congr rfl fun e _ => ?_)
    by_cases hl : g.left e ∈ A
    · have hz : D.coupling e = 0 := by simp [D,environment,Graph.weaken,pull_on A hl]
      rw [hz,zero_mul,zero_mul]
    by_cases hr : g.right e ∈ A
    · have hz : D.coupling e = 0 := by simp [D,environment,Graph.weaken,pull_on A hr]
      rw [hz,zero_mul,zero_mul]
    have hd : B.charge e = C.charge e := by
      change XY.evaluation (oneRoot (S ∪ A) (g.left e)) /
        XY.evaluation (oneRoot (S ∪ A) (g.right e)) = _
      rw [hu _ hl,hu _ hr]
      rfl
    rw [hd]
  rw [← response_eq_fixed,← response_eq_fixed,response_one,response_one,hu x hx]
  let p := XY.evaluation (oneRoot S x) / XY.evaluation none
  change fourier B.charge D.coupling p = fourier C.charge D.coupling p
  rw [XY.fourier,XY.fourier,XY.coefficient,XY.coefficient,XY.partition,XY.partition,he]

theorem pin_le (hq : 0 ≤ q) (S : Finset V) {x : V} (hx : x ∉ A) :
    fixed (environment (environment (identify g (oneRoot A)) q) (mute V))
      (some x) (S.image some) ≤ fixed (environment g (pull A q)) x S := by
  rw [clear_root A g hq]
  have h := fixed_merged (environment g (pull A q)) A S x
  rw [show oneRoot A x = some x from ite_eq_right hx,pin_void A g S hx] at h
  exact h

theorem row_le (hq : 0 ≤ q) {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    response (environment g (pull A q)) 1 x y ≤
      response (environment (identify g (oneRoot A)) q) 1 (some x) (some y) := by
  rw [response_one,response_one]
  let G := environment g (q ∘ oneRoot A)
  refine (FixedCenter.Four.Word.fourier_mono g.charge (g.weaken_nonneg (pull A q))
    (g.weaken_mono (pull_le A hq)) _).trans ?_
  refine project G (oneRoot A) _ _ ?_
  intro θ
  change θ (oneRoot A x) / θ (oneRoot A y) = θ (some x) / θ (some y)
  simp [oneRoot,hx,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port
