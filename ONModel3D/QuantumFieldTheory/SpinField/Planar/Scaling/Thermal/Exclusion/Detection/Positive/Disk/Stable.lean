module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Clamp

/-! Interior actions commute with pointwise scalars in a rim
representation. Their compositions retain this property and the
physical space they preserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)
open Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Disk.Cone (Member)

variable {S : Mask h} {hh : 1 ≤ h}

def Multiple (S : Mask h) (hh : 1 ≤ h) (v w : State) (g : Base S → ℝ) : Prop :=
  ∀ᵐ p ∂law S, rim S hh v p = g p • rim S hh w p

variable {x y z : State} {f g : Base S → ℝ}

theorem Multiple.scale (x : State) (a : ℝ) :
    Multiple S hh (a • x) x (fun _ => a) := by
  unfold Multiple
  rw [map_smul]
  exact Lp.coeFn_smul _ _

theorem Multiple.add (hx : Multiple S hh x z f) (hy : Multiple S hh y z g) :
    Multiple S hh (x+y) z (fun p => f p + g p) := by
  unfold Multiple
  rw [map_add]
  filter_upwards [hx,hy,Lp.coeFn_add (rim S hh x) (rim S hh y)] with p he hj hp
  rw [hp,Pi.add_apply,he,hj,add_smul]

theorem Multiple.trans (hx : Multiple S hh x y f) (hy : Multiple S hh y z g) :
    Multiple S hh x z (fun p => f p * g p) := by
  filter_upwards [hx,hy] with p he hj
  rw [he,hj,smul_smul]

theorem Multiple.dist (hx : Multiple S hh x z f) (hy : Multiple S hh y z g)
    {ε : ℝ} (he : ∀ p, |f p - g p| ≤ ε) : dist x y ≤ ε * ‖z‖ := by
  rw [← (rim S hh).dist_map,← (rim S hh).norm_map z,dist_eq_norm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hx,hy,Lp.coeFn_sub (rim S hh x) (rim S hh y)] with p hi hj hp
  rw [hp,Pi.sub_apply,hi,hj,← sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (he p) (norm_nonneg _)

section Family

variable {ι : Type*} {l : Filter ι} {P : Fiber} {F : Frame P l} {d : ι → ℕ}
  {R : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i}
  {T U : ι → State → State}

def Carries (F : Frame P l) (T : ι → State → State) : Prop :=
  ∀ v, Member F v → Member F (fun i => T i (v i))

structure Stable (F : Frame P l) (R : ∀ i, Mask (d i)) (hd : ∀ i, 1 ≤ d i)
    (T : ι → State → State) : Prop where
  carries : Carries F T
  multiple : ∀ i x y g, Multiple (R i) (hd i) x y g → Multiple (R i) (hd i) (T i x) (T i y) g

theorem Stable.id : Stable F R hd (fun _ x => x) :=
  ⟨fun _ hv => hv,fun _ _ _ _ h => h⟩

theorem Stable.comp (ht : Stable F R hd T) (hu : Stable F R hd U) :
    Stable F R hd (fun i x => T i (U i x)) :=
  ⟨fun _ hv => ht.carries _ (hu.carries _ hv),
    fun i _ _ _ h => ht.multiple i _ _ _ (hu.multiple i _ _ _ h)⟩

theorem stable {Y : ∀ i, Operator (R i)}
    (ha : Carries F (fun i x => actual (hd i) (Y i) x)) :
    Stable F R hd (fun i x => actual (hd i) (Y i) x) := by
  refine ⟨ha,fun i x y g he => ?_⟩
  filter_upwards [he,actual_ae (hd i) (Y i) x,actual_ae (hd i) (Y i) y] with p hp hx hy
  rw [hx,hy,hp,map_smul]

end Family
end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
