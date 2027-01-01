module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Field.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pressure.Line.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Perturbations controlled by the unit majorant stay positive on the whole segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}
open Source.Expansion (Segment)
open Single.Pressure (Small Power)
open Source (quadratic quadratic_nonneg)
open Equator.Quiet.Profile.Insertion (cut_mem cut_compact cut_one cut_zero cut_smooth)
open Source.Motion (quadratic_norm)
open Optics (Constants)
variable {R T j e σ : ℝ}
variable {w : Window}
variable {η J : ℝ}
open Single (Station reach fixed singleCost Regular)
variable {s : Schedule F.ν B} {n m k : ℕ} {Z E : ℝ} {v₀ : Point 2 → ℝ}

def budget (B : ℝ) := B^2+2

structure Zone (F : Frame) (R t η : ℝ) (f : Point 2 → ℝ) : Prop where
  compact : CompactSource f
  bound : ∀ y, |f y - cap F R t 0 y| ≤ η*cut R y
  regular : ∀ y, ‖y‖ ≤ 1 → |f y-f 0| ≤ ‖y‖^(1/2:ℝ)

theorem flat (h : Optics.Constants F.ν B) (ha : Limit B η J) (hr : 1 ≤ R)
    (ht : t ∈ Icc (0:ℝ) 1) : Zone F R t η (cap F R t 0) := by
  refine ⟨(cap_positive h (zero_lt_one.trans_le hr) ht.1 le_rfl).toCompactSource,
    fun y => ?_,fun y hy => ?_⟩
  · rw [sub_self,abs_zero]
    exact mul_nonneg ha.positive.le (cut_mem ..).1
  have he := cap_regular h hr ht.1 (le_refl 0) y hy
  rw [mul_zero,zero_mul] at he
  exact he.trans (by positivity)

theorem Input.zero (h : Input R η g) : g 0 = 0 := by
  have he := h.local_bound 0 (by simp)
  simpa [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)] using he

theorem moved (h : Optics.Constants F.ν B) (ha : Limit B η J) (hr : 1 ≤ R)
    (ht : t ∈ Icc (0:ℝ) 1) (hg : Input R η g) (he : |e| ≤ 1) :
    Zone F R t η (affine (cap F R t 0) g e) := by
  have hf := flat h ha hr ht
  refine ⟨Source.Expansion.compact hf.compact hg.compact _,fun y => ?_,fun y hy => ?_⟩
  · simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans
      ((hg.bound y).trans (ha.unit_bound hr y))
  have hc : cap F R t 0 y = cap F R t 0 0 := by
    have hv := cap_regular h hr ht.1 (le_refl 0) y hy
    simpa [sub_eq_zero] using hv
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hg.zero,mul_zero,
    add_zero,hc,add_sub_cancel_left,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hg.local_bound _ hy)

theorem Zone.active (hf : Zone F R t η f) (h : Optics.Constants F.ν B) (ha : Limit B η J)
    (hr : 1 ≤ R) (ht : t ∈ Icc (0:ℝ) 1) (hg : Input R η g) (he : |e| ≤ 1) :
    PositiveSource (affine f g e) (budget B) := by
  refine ⟨Source.Expansion.compact hf.compact hg.compact _,fun y => ?_⟩
  have hz := abs_le.mp (hf.bound y)
  have hg' := abs_le.mp (show |e*g y| ≤ η*cut R y by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans
      ((hg.bound y).trans (ha.unit_bound hr y)))
  change f y+e*g y ∈ Icc (0:ℝ) (budget B)
  have h₀ : 2*η*cut R y ≤ cap F R t 0 y := by
    rw [cap,zero_mul,mul_comm (2*η)]
    exact mul_le_mul_of_nonneg_left (ha.floor.trans (value_lower h ht)) (cut_mem ..).1
  have h₁ := ((cap_positive h (zero_lt_one.trans_le hr) ht.1 le_rfl).range y).2
  have h₂ := (mul_le_of_le_one_right ha.positive.le (cut_mem R y).2).trans ha.small
  unfold budget
  constructor <;> linarith only [hz.1,hz.2,hg'.1,hg'.2,h₀,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pressure
end
