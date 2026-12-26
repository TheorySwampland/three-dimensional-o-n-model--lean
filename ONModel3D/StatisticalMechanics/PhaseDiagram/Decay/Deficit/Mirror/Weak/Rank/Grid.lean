module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample.Grid

/-! Pass the box number of each active label to the tangential rank estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset
open Price (mem_coarse)
open Price renaming coarse → cutTo
open Resample (grids slice)
open Box (span height grid)

variable {B f n g W R k K M : ℕ} {A : Layout B f} {ε b s X : ℝ}
  {r : Fin n → Fin B} {D : Finset (Tag f n)} {ξ : Tag f n → Site}

def restrict (D : Finset (Tag f n)) (ξ : Tag f n → Site) : ↥D → Site :=
  fun i => ξ i

def sets (A : Layout B f) (X : ℝ) (D : Finset (Tag f n)) (ξ : Tag f n → Site) :=
  selected (restrict D ξ) X (cutTo (A.except n) D)

theorem restrict_inj : Set.InjOn (restrict D) (grids A R W D : Set (Tag f n → Site)) := by
  intro x hx y hy h
  funext i
  by_cases hi : i ∈ D
  · exact congrFun h ⟨i,hi⟩
  · exact ((mem_sample.mp hx).2 i hi).trans ((mem_sample.mp hy).2 i hi).symm

theorem blocked (i : ↥D) (hi : i ∉ cutTo (isolated baseExponent X D ξ) D) :
    Paired (restrict D ξ) (close X) i := by
  have hh : i.val ∉ isolated baseExponent X D ξ := mt mem_coarse.mpr hi
  rw [isolated,mem_filter, and_iff_right i.property] at hh
  push Not at hh
  obtain ⟨j,hj,hj',hj₁⟩ := hh 1 (by decide)
  obtain ⟨u,hu,hu',hu₁⟩ := hh 2 (by decide)
  refine ⟨⟨⟨j,hj⟩,fun e => hj' (congrArg Subtype.val e),?_⟩,
    ⟨⟨u,hu⟩,fun e => hu' (congrArg Subtype.val e),?_⟩⟩
  · rw [gap,coord₁,coord₁]; exact hj₁.le
  · rw [gap,coord₂,coord₂]; exact hu₁.le

theorem bounded (h : Rough.Scales g W R s) (hξ : ξ ∈ grids A R W D) (i : ↥D) (a : Fin 3) :
    |((restrict D ξ i a):ℝ) - (0:Site) a| ≤ 3 * ((R:ℝ)/W) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ((mem_sample.mp hξ).1 i i.property)
  have ht := Box.span_bound h.w_one h.le
  have hx := h.ratio
  have hv : (height A R W i.val : ℝ) ≤ 3*((R:ℝ)/W) := by
    unfold height
    split
    · exact ht
    push_cast; linarith
  have hl := h₁ a
  have hr := h₂ a
  rw [Pi.zero_apply,Int.cast_zero,sub_zero,abs_le]
  fin_cases a <;> simp [restrict] at hl hr ⊢ <;>
    (have hl' := (Int.cast_le (R := ℝ)).mpr hl
     have hr' := (Int.cast_le (R := ℝ)).mpr hr
     push_cast at hl' hr'
     constructor <;> linarith)

theorem normal_le (hξ : ξ ∈ grids A R W D) (i : ↥D) (hi : i ∉ cutTo (A.except n) D) :
    |((restrict D ξ i 0):ℝ)| ≤ 2 := by
  have h := (mem_sample.mp hξ).1 i i.property
  have hh : i.val ∉ A.except n := mt mem_coarse.mpr hi
  rw [Resample.grid,grid,height,ite_eq_right hh,mem_Icc] at h
  have he : |ξ i 0| ≤ 2 := abs_le.mpr ⟨le_trans (by norm_num : -(2:ℤ) ≤ 0) (h.1 0),h.2 0⟩
  exact_mod_cast he

theorem grid_price (h : Rough.Scales g W R s) (h₂ : 2 ≤ close (R/W))
    (hy : 4 * close (R/W) < far (R/W))
    (hξ : ξ ∈ grids A R W D)
    (he : Few #(D ∩ A.except n) #D) (hh : Few #(isolated baseExponent (R/W) D ξ) #D) :
    chargePower (R/W) ^ #D ≤ price (R/W) (restrict D ξ) *
      bonus (R/W) ^ #(sets A (R/W) D ξ) := by
  have hv : Few #(cutTo (isolated baseExponent (R/W) D ξ) D) (Fintype.card ↥D) := by
    rw [Block.card_coarse,Fintype.card_coe,inter_eq_right.mpr
      (show isolated baseExponent (R/W) D ξ ⊆ D from filter_subset _ _)]
    exact hh
  have hu : Few #(cutTo (A.except n) D) (Fintype.card ↥D) := by
    rwa [Block.card_coarse,Fintype.card_coe]
  simpa only [sets,Fintype.card_coe] using
    paid h.ratio hy (fun i hi => (normal_le hξ i hi).trans h₂) blocked hu hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
