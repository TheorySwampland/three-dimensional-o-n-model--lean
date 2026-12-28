module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed number of complete patches cover the entire outer
layer. We keep a slightly larger free volume so that every patch
is nontrivial, including at corners of the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open Thermal.Ring.Face (Index center center_mem center_normal)
open Thermal.Length.Weak (left mem_left)
open Critical

variable {s d N t : ℕ} {c : Site}

def patch (N t : ℕ) (c : Site) := univ.filter (fun x : ↥(box N) => x.val-c ∈ box t)

theorem mem_patch {x : ↥(box N)} : x ∈ patch N t c ↔ x.val-c ∈ box t := by
  simp [patch]

theorem patch_many {R : ℕ} (ht : 1 ≤ t) (hN : R+1 ≤ N) (hc : c ∈ box R) :
    (patch N t c).Nontrivial := by
  let v : Site := Pi.single 0 1
  have hv : ‖v‖ = 1 := by rw [show v = Pi.single 0 (1:ℤ) from rfl,Pi.norm_single,norm_one]
  have hc' := Cut.box_subset (by omega : R ≤ N) hc
  have hv' : c+v ∈ box N := by
    refine mem_box_norm.mpr ((norm_add_le _ _).trans ?_)
    rw [hv]
    exact (add_le_add (mem_box_norm.mp hc) le_rfl).trans
      (by exact_mod_cast hN)
  refine ⟨⟨c,hc'⟩,mem_patch.mpr (by simp [mem_box_norm]),⟨c+v,hv'⟩,mem_patch.mpr ?_,?_⟩
  · change c+v-c ∈ box t
    rw [add_sub_cancel_left,mem_box_norm,hv]
    exact Nat.one_le_cast.mpr ht
  intro he
  have hz : c = c+v := congrArg Subtype.val he
  have h := congrArg (fun x => ‖x-c‖) hz
  simp only [sub_self,norm_zero,add_sub_cancel_left,hv,zero_ne_one] at h

theorem center_lower (t : ℕ) (j : Index 40) : 40*(t:ℝ) ≤ ‖center 40 t j‖ := by
  refine le_trans ?_ (norm_le_pi_norm _ j.1.1)
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast,center_normal]
  push_cast
  exact le_rfl

theorem patch_far (hs : 1 ≤ s) (hd : 40*s ≤ d) (hu : d ≤ 40*t) (hN : 41*t ≤ N)
    (j : Index 40) :
    Far s d (patch N t (center 40 t j)) (center 40 t j) := by
  have ht : s ≤ t := by omega
  have hr : (d:ℝ) ≤ 40*t := by exact_mod_cast hu
  have hc := center_lower t j
  refine ⟨hs,hd,by omega,patch_many (hs.trans ht) (by omega : 40*t+1 ≤ N) (center_mem _ _ _),?_,?_,?_⟩
  · linarith only [hr,hc,norm_nonneg (center 40 t j)]
  · intro x hx
    have hp := mem_box_norm.mp (mem_patch.mp hx)
    rw [norm_sub_rev] at hp
    linarith only [hr,hc,hp,norm_le_norm_sub_add (center 40 t j) x.val,
      Nat.cast_nonneg (α := ℝ) t]
  intro z hz u hu'
  refine ⟨t,hs.trans ht,fun _ hx => mem_patch.mp hx,j.1.1,?_⟩
  have h₀ := center_normal 40 t j
  have h₁ := Pressure.box_mem_iff _ _ |>.mp hz j.1.1
  rw [Int.abs_eq_natAbs]
  omega

def skin (N t : ℕ) := univ.biUnion (fun j : Index 40 => patch N t (center 40 t j))

theorem skin_cover (ht : 1 ≤ t) (hd : 39*t ≤ d+1) (hu : d+1 ≤ 40*t)
    (x : ↥(box N)) (hx : x.val ∈ box (d+1)) (hx' : x.val ∉ box d) :
    x ∈ skin N t := by
  let y : ↥(box (40*t)) := ⟨x.val,Cut.box_subset hu hx⟩
  have hy : y ∈ Thermal.Ring.Face.outer 40 t :=
    Thermal.Ring.Face.mem_outer.mpr fun h =>
      hx' (Cut.box_subset (show (40-1)*t-1 ≤ d by omega) h)
  obtain ⟨j,hj⟩ := Thermal.Ring.Face.cover (by decide : 32 ≤ 40) ht hy
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_patch.mpr (mem_filter.mp hj).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
end
