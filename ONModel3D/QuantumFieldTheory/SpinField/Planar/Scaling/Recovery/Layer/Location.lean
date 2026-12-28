module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cell
import Mathlib.Tactic.Linarith

/-! A lattice cube and its mirror cover the two physical records.
Moving the faces inwards by four lattice steps puts the entire
measurement region strictly inside the original open cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer

open Critical Scaling Filter StatisticalMechanics
open LayerBridge.Patch (cell mem_cell)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Foundation
open scoped Topology

def radius (a : Spacing) := ⌈a.val⁻¹⌉₊

def center (n : ℕ) : Site := Pi.single 0 (-(2*(n:ℤ)))

theorem grows : Tendsto radius atBot atTop := by
  have h : Tendsto (fun a : Spacing => a.val⁻¹) atBot atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_spacing_zero,
      Eventually.of_forall fun a => a.property⟩)
  exact tendsto_nat_ceil_atTop.comp h

private theorem inside (a : Spacing) (x : Site) :
    x ∈ location a ⁻¹' cube ↔
      -3*a.val⁻¹ < (x 0 : ℝ) ∧ (x 0 : ℝ) < -a.val⁻¹ ∧
      (-a.val⁻¹ < (x 1 : ℝ) ∧ (x 1 : ℝ) < a.val⁻¹) ∧
      (-a.val⁻¹ < (x 2 : ℝ) ∧ (x 2 : ℝ) < a.val⁻¹) := by
  have l (u v : ℝ) : u < a.val*v ↔ u*a.val⁻¹ < v := by
    rw [← div_eq_mul_inv, div_lt_iff₀ a.property, mul_comm a.val]
  have r (u v : ℝ) : a.val*v < u ↔ v < u*a.val⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ a.property, mul_comm a.val]
  simp only [Set.mem_preimage,cube,Set.mem_ofPred_eq,location,abs_lt,l,r,neg_one_mul,one_mul]

theorem cover (a : Spacing) :
    location a ⁻¹' cube ⊆ (move (center (radius a)) (box (radius a)) : Set Site) := by
  let n := radius a
  have hlo : a.val⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
  have hhi : (n : ℝ) < a.val⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr a.property.le)
  intro x hx
  obtain ⟨hl,hr,h₁,h₂⟩ := (inside a x).mp hx
  have ha : -3*(n:ℤ) ≤ x 0 := by
    exact_mod_cast (show -3*(n:ℝ) ≤ x 0 by linarith only [hlo,hl])
  have hb : x 0 < 1-(n:ℤ) := by
    exact_mod_cast (show (x 0 : ℝ) < 1-(n:ℝ) by linarith only [hr,hhi])
  have bound (i : Fin 3) (h : -a.val⁻¹ < (x i : ℝ) ∧ (x i : ℝ) < a.val⁻¹) :
      -(n:ℤ) ≤ x i ∧ x i ≤ n := by
    exact_mod_cast (show -(n:ℝ) ≤ x i ∧ (x i : ℝ) ≤ n by constructor <;> linarith)
  change x ∈ cell n (center n)
  rw [mem_cell]
  intro i
  fin_cases i
  · simp [center]
    omega
  · simpa [center] using bound 1 h₁
  · simpa [center] using bound 2 h₂

theorem mirror_cover (a : Spacing) :
    axisReflection 0 0 '' (location a ⁻¹' cube) ⊆
      (move (-center (radius a)) (box (radius a)) : Set Site) := by
  rintro _ ⟨x,hx,rfl⟩
  have h := mem_cell.mp (show x ∈ cell (radius a) (center (radius a)) from cover a hx)
  change axisReflection 0 0 x ∈ cell (radius a) (-center (radius a))
  rw [mem_cell]
  intro i
  have he := h i
  by_cases hi : i = 0
  · subst i
    simp only [axisReflection, Function.update_self, zero_sub, Pi.neg_apply]
    omega
  · simpa [center, axisReflection, hi] using he

theorem far {n p : ℕ} (h : p < 3*n) :
    Disjoint (move (-center n) (box n)) (move (center n) (box p)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hu := mem_cell.mp (show x ∈ cell n (-center n) from hx) 0
  have hv := mem_cell.mp (show x ∈ cell p (center n) from hy) 0
  simp only [center, Pi.neg_apply, Pi.single_eq_same] at hu hv
  omega

theorem interior (a : Spacing) {p : ℕ} (hp : p+4 ≤ radius a) :
    (move (center (radius a)) (box p) : Set Site) ⊆ location a ⁻¹' cube := by
  let n := radius a
  have hhi : (n : ℝ) < a.val⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr a.property.le)
  have hlo : a.val⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
  have hr : (p:ℝ)+4 ≤ n := by exact_mod_cast hp
  intro x hx
  have h := mem_cell.mp (show x ∈ cell p (center n) from hx)
  have h₀ : -(p:ℝ) ≤ (x 0 : ℝ) - -(2*(n:ℝ)) ∧ (x 0 : ℝ) - -(2*(n:ℝ)) ≤ p := by
    have hm := h 0
    simp only [center,Pi.single_eq_same] at hm
    exact_mod_cast hm
  have side (i : Fin 3) (hi : i ≠ 0) : -a.val⁻¹ < (x i : ℝ) ∧ (x i : ℝ) < a.val⁻¹ := by
    have hm := h i
    simp [center,hi] at hm
    have he : -(p:ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ p := by exact_mod_cast hm
    constructor <;> linarith only [he,hr,hhi]
  rw [inside]
  exact ⟨by linarith only [h₀,hr,hhi], by linarith only [h₀,hr,hlo],
    side 1 (by decide), side 2 (by decide)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer
end
