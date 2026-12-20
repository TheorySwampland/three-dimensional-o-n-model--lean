module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Keep one injective neighborhood in a dyadic chart. A layer block
whose origin is sufficiently far from the seam is entirely inside the
observation cube, including the next layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

open Pressure

abbrev Position (k d : ℕ) := ZMod (2^(k+2)) × Fin (d*d)

def anchor (k Q d : ℕ) (p : Position k d) : Site := origin k Q d p.1 p.2

def halfSide (k : ℕ) : ℕ := 2^(k+1)

def radius (k : ℕ) := halfSide k - 3

def interior (k Q d : ℕ) : Finset (Position k d) :=
  Finset.univ.filter fun p => anchor k Q d p ∈ box (halfSide k - (Q+3))

variable {k Q d : ℕ}

theorem double_halfSide (k : ℕ) : 2^(k+2) = halfSide k * 2 := pow_succ 2 (k+1)

theorem injective_chart (hk : 3 ≤ halfSide k) :
    Set.InjOn (dyadicProjection k) (neighborhood (box (radius k+1)) : Set Site) := by
  intro x hx y hy he
  funext i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (2^(k+2))).mp (congrFun he i)
  have h₁ := (box_mem_iff x _).mp (Activation.neighborhood_box _ hx) i
  have h₂ := (box_mem_iff y _).mp (Activation.neighborhood_box _ hy) i
  refine (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_)).symm
  rw [double_halfSide]
  unfold radius at h₁ h₂
  omega

theorem anchor_zero (p : Position k d) :
    anchor k Q d p 0 = (p.1.val:ℤ) - (halfSide k:ℤ) := by
  simp [anchor,origin,halfSide]

theorem anchor_first (p : Position k d) :
    anchor k Q d p 1 = (((finProdFinEquiv.symm p.2 : Fin d × Fin d).1.val : ℤ) * Q) -
      (halfSide k:ℤ) := by
  simp [anchor,origin,halfSide]

theorem anchor_second (p : Position k d) :
    anchor k Q d p 2 = (((finProdFinEquiv.symm p.2 : Fin d × Fin d).2.val : ℤ) * Q) -
      (halfSide k:ℤ) := by
  simp [anchor,origin,halfSide]

theorem anchor_injective (k d : ℕ) (hQ : 0 < Q) : Function.Injective (anchor k Q d) := by
  intro p q he
  have h (i : Fin 3) := congrFun he i
  refine Prod.ext (ZMod.val_injective _ ?_) (finProdFinEquiv.symm.injective ?_)
  · have h₀ := h 0
    rw [anchor_zero,anchor_zero] at h₀
    omega
  · have hn : (Q:ℤ) ≠ 0 := by positivity
    have h₁ := h 1
    have h₂ := h 2
    rw [anchor_first,anchor_first] at h₁
    rw [anchor_second,anchor_second] at h₂
    apply Prod.ext
    · exact Fin.ext (Int.ofNat_inj.mp (mul_right_cancel₀ hn (sub_left_inj.mp h₁)))
    · exact Fin.ext (Int.ofNat_inj.mp (mul_right_cancel₀ hn (sub_left_inj.mp h₂)))

theorem anchor_mem (h : 2^(k+2) = d * Q) (p : Position k d) :
    anchor k Q d p ∈ box (halfSide k) := by
  have h₀ := p.1.val_lt
  have hh := double_halfSide k
  have hb (i : Fin d) : i.val * Q ≤ d * Q := Nat.mul_le_mul_right Q i.isLt.le
  rw [box_mem_iff]
  intro i
  fin_cases i
  · rw [show (⟨0,by decide⟩ : Fin 3) = 0 from rfl,anchor_zero]
    omega
  · change _ ≤ anchor k Q d p 1 ∧ anchor k Q d p 1 ≤ _
    rw [anchor_first,← Int.natCast_mul]
    have := hb (finProdFinEquiv.symm p.2).1
    omega
  · change _ ≤ anchor k Q d p 2 ∧ anchor k Q d p 2 ≤ _
    rw [anchor_second,← Int.natCast_mul]
    have := hb (finProdFinEquiv.symm p.2).2
    omega

theorem offset_bound (x : Cell Q) (i : Fin 3) : 0 ≤ offset x i ∧ offset x i ≤ (Q:ℤ) := by
  fin_cases i <;> simp [offset]

theorem step_bound (i : Fin 3) : 0 ≤ step i ∧ step i ≤ 1 := by
  fin_cases i <;> simp [step]

theorem interior_mem (hk : Q+3 ≤ halfSide k) {p : Position k d} (hp : p ∈ interior k Q d)
    (x : Cell Q) : anchor k Q d p + offset x ∈ box (radius k+1) ∧
      anchor k Q d p + step + offset x ∈ box (radius k+1) := by
  have ha := (box_mem_iff _ _).mp (Finset.mem_filter.mp hp).2
  rw [box_mem_iff,box_mem_iff]
  constructor <;> intro i <;> simp only [Pi.add_apply,radius] <;>
    have h₁ := ha i <;> have h₂ := offset_bound x i <;> have h₃ := step_bound i <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
