module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono
import ONModel3D.StatisticalMechanics.Prism.Volume

/-! Rayleigh comparison for a pair of nonnegative fields on disjoint
supports. After fixing the couplings, removing a portion of one field
increases the transverse kernel. This gives subadditivity over patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian StatisticalMechanics
open Stiffness.Slab (kernel)
open Stress.Fixed.Construction.WallGate
open Susceptibility.Ray (axes)

namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V)
  {J J' : E → ℝ} {f g f' g' : V → ℝ}

abbrev cross (J : E → ℝ) (f g : V → ℝ) : ℝ :=
  Angle.cross u v J f g

theorem nonneg (hJ : ∀ e, 0 ≤ J e) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ cross u v J f g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hf x) (hg y)) (Stiffness.Slab.kernel_nonneg axes hJ _ _)

theorem mono (hJ : ∀ e, 0 ≤ J e) (hJ' : ∀ e, J e ≤ J' e)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hf' : ∀ x, f x ≤ f' x) (hg' : ∀ x, g x ≤ g' x)
    (hd : ∀ x, f' x = 0 ∨ g' x = 0) : cross u v J f g ≤ cross u v J' f' g' :=
  Angle.cross_mono u v hJ hJ' hf hg hf' hg' (fun x => mul_eq_zero.mpr (hd x))

theorem patches {ι : Type} [Fintype ι] (hJ : ∀ e, 0 ≤ J e) (hf : ∀ x, 0 ≤ f x)
    (q : ι → V → ℝ) (hq : ∀ i x, 0 ≤ q i x) :
    cross u v J f (∑ i, q i) ≤ ∑ i, cross u v J f (q i) := by
  let w := ∑ i, q i
  have hle (i : ι) (x : V) : q i x ≤ w x := by
    rw [show w x = ∑ j, q j x from Finset.sum_apply _ _ _]
    exact Finset.single_le_sum (fun j _ => hq j x) (Finset.mem_univ i)
  simp only [cross, Angle.cross, Susceptibility.Ray.T]
  rw [Finset.sum_comm (f := fun i x =>
    ∑ y, f x * q i y * kernel (N := 2) 0 1 u v J (f + q i) x y)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm (f := fun i y =>
    f x * q i y * kernel (N := 2) 0 1 u v J (f + q i) x y)]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf x) (hq i y))
  exact Stiffness.Slab.kernel_anti (by decide) (by decide) axes hJ
    (fun z => add_nonneg (hf z) (hq i z)) (fun z => add_le_add le_rfl (hle i z)) x y

end Graph

/-- The same mixed response at variable inverse temperature. -/
def latticeCross (Λ : Finset Site) (β : ℝ) (f g : ↥Λ → ℝ) : ℝ :=
  Graph.cross (graph Λ).left (graph Λ).right (fun _ => β) f g

theorem latticeCross_eq_mean (Ω : Finset Site) (β : ℝ) (f g : ↥Ω → ℝ) :
    latticeCross Ω β f g =
      LeeYang.mean (N := 2)
        (Stiffness.Slab.act 0 (graph Ω).left (graph Ω).right (fun _ => β) (f + g))
        (fun η => LeeYang.projection f 1 η * LeeYang.projection g 1 η) := by
  have hm := Stiffness.Slab.mean_double
    (Stiffness.Slab.continuous_act (N := 2) 0 (graph Ω).left (graph Ω).right
      (fun _ => β) (f + g))
    (F := fun x y η => (η x).val 1 * (η y).val 1)
    (fun x y => (ExternalField.Decay.continuous_coord x 1).mul
      (ExternalField.Decay.continuous_coord y 1)) (fun x y => f x * g y)
  refine hm.symm.trans (congrArg _ (funext fun η => ?_))
  rw [LeeYang.projection, LeeYang.projection, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem exp_exchange (Ω : Finset Site) (β : ℝ) (η : Pattern 2 Ω) :
    Real.exp (LayerBridge.Capacity.exchange (graph Ω).left (graph Ω).right
      (fun _ => β) η) = weight β Ω 0 η := by
  rw [← Prism.freeWeight_fill β Ω PhaseDiagram.XY.aligned, Prism.freeWeight_eq_sum,
    ← Finset.sum_coe_sort, Finset.mul_sum]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  obtain ⟨hx, hy⟩ := PhaseDiagram.XY.Current.mem_internal.mp e.property
  simp only [fillRegion, dite_eq_left hx, dite_eq_left hy]
  rfl

theorem latticeCross_le_critical {Λ : Finset Site} {β : ℝ} {f g : ↥Λ → ℝ}
    (hβ : 0 ≤ β) (hχ : β ≤ betaChi) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hd : ∀ x, f x = 0 ∨ g x = 0) : latticeCross Λ β f g ≤ cross Λ f g :=
  Graph.mono _ _ (fun _ => hβ) (fun _ => hχ) hf hg (fun _ => le_rfl) (fun _ => le_rfl) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
