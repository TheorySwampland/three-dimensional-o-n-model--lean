module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Sized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Window.Flip
import Mathlib.Tactic.Positivity

/-! A common dilation costs a constant in the pair bound.
Half turns preserve all distances. Neither action changes the table
of fees. A fixed sheet can be used over every parameter space. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology

open Thermal.Dose.Leg (half half_apply half_twice)
variable {α s : ℝ} {X : Type} [TopologicalSpace X]

namespace Track

private theorem smaller {s : ℝ} (hs : 0 < s) (hl : s ≤ 1)
    {x : Point 2} (hx : x ≠ 0 ∧ radius x < 1) :
    s • x ≠ 0 ∧ radius (s • x) < 1 := by
  refine ⟨smul_ne_zero hs.ne' hx.1,?_⟩
  rw [radius_smul hs.le]
  exact (mul_le_of_le_one_left (radius_pos hx.1).le hl).trans_lt hx.2

def rescale (A : Track α X) (hα : 0 < α) (hs : 0 < s) (hs' : s ≤ 1) :
    Track α X where
  n := A.n
  q := A.q
  z x := s • A.z x
  continuous := A.continuous.const_smul s
  good x := (A.good x).shrink hs hs'
  range := by
    obtain ⟨S,hS,hg,ha⟩ := A.range
    refine ⟨_,hS.image (continuous_id.const_smul s : Continuous (fun x : Point 2 => s • x)),
      ?_,fun x i => Set.mem_image_of_mem _ (ha x i)⟩
    rintro _ ⟨x,hx,rfl⟩
    exact smaller hs hs' (hg x hx)
  d := A.d
  paid := by
    obtain ⟨M,hM,hm⟩ := A.paid
    have hc : 1 ≤ s^(-α) := by
      rw [Real.rpow_neg hs.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hs _)).mpr
        (Real.rpow_le_one hs.le hs' hα.le)
    refine ⟨s^(-α)*M,one_le_mul_of_one_le_of_one_le hc hM,fun x =>
      ⟨(hm x).pos,(hm x).le,?_⟩⟩
    intro i j hij
    have hg : gap α (s • A.z x i) (s • A.z x j) ≤ s^(-α) * gap α (A.z x i) (A.z x j) := by
      rw [gap,gap,← smul_sub,radius_smul hs.le,Real.mul_rpow hs.le (show 0 ≤ radius (A.z x i-A.z x j) from Real.sqrt_nonneg _),
        mul_add,mul_one]
      exact add_le_add_left hc _
    refine (mul_le_mul_of_nonneg_left hg (mul_pos ((hm x).pos i) ((hm x).pos j)).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hm x).pair i j hij) (zero_le_one.trans hc)

private theorem rotated (i : Fin 3) {x : Point 2} (hx : x ≠ 0 ∧ radius x < 1) :
    half i x ≠ 0 ∧ radius (half i x) < 1 := by
  refine ⟨?_,(half_radius i x).trans_lt hx.2⟩
  intro he
  have hx' := congrArg (half i) he
  rw [half_twice] at hx'
  exact hx.1 (hx'.trans (by ext k; simp [half_apply]))

private theorem turn_gap (i : Fin 3) (x y : Point 2) :
    gap α (half i x) (half i y) = gap α x y := by
  have he : half i x - half i y = half i (x-y) := by
    ext k
    by_cases h : k = i
    · simp [half_apply,h]
    · simp [half_apply,h,sub_eq_add_neg,add_comm]
  rw [gap,gap,he,half_radius]

def turn (A : Track α X) (i : Fin 3) : Track α X where
  n := A.n
  q := A.q
  z x := half i ∘ A.z x
  continuous := continuous_pi fun j => (half_continuous i).comp
    ((continuous_apply j).comp A.continuous)
  good x := (A.sheet x).turn i |>.good
  range := by
    obtain ⟨S,hS,hg,ha⟩ := A.range
    refine ⟨_,hS.image (half_continuous i),?_,fun x j => Set.mem_image_of_mem _ (ha x j)⟩
    rintro _ ⟨x,hx,rfl⟩
    exact rotated i (hg x hx)
  d := A.d
  paid := by
    obtain ⟨M,hM,hm⟩ := A.paid
    refine ⟨M,hM,fun x => ⟨(hm x).pos,(hm x).le,?_⟩⟩
    intro j k hjk
    simp only [Function.comp_apply,turn_gap]
    exact (hm x).pair j k hjk

def fixed (α : ℝ) (a : Sheet) (X : Type) [TopologicalSpace X] : Track α X where
  n := a.n
  q := a.q
  z _ := a.z
  continuous := continuous_const
  good _ := a.good
  range := by
    refine ⟨_,(Set.finite_range a.z).isCompact,?_,fun _ i => Set.mem_range_self i⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨a.good.2.1 i,a.good.2.2 i⟩
  d _ _ := 1
  paid := by
    let f (p : Fin a.n × Fin a.n) := gap α (a.z p.1) (a.z p.2)
    obtain ⟨M,hM⟩ := (Set.finite_range f).bddAbove
    refine ⟨max 1 M,le_max_left ..,fun _ => ⟨fun _ => one_pos,fun _ => le_rfl,?_⟩⟩
    intro i j _
    rw [one_mul,one_mul]
    exact (hM (Set.mem_range_self (i,j))).trans (le_max_right ..)

@[simp] theorem rescale_fee (A : Track α X) (hα : 0 < α) (hs : 0 < s) (hs' : s ≤ 1) (x : X) :
    (A.rescale hα hs hs').fee x = A.fee x := rfl

@[simp] theorem turn_fee (A : Track α X) (i : Fin 3) (x : X) :
    (A.turn i).fee x = A.fee x := rfl

@[simp] theorem fixed_fee (α : ℝ) (a : Sheet) (x : X) :
    (fixed α a X).fee x = 1 := by simp [fee,fixed]

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
