module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Geometry of a reflected strip
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)


variable {r n : ℕ} {a : ℤ} {E : Finset Site}

def side (a : ℤ) (b : Fin 2) (x : Site) : Site :=
  if b = 0 then x else axisReflection 0 (2*a) x

theorem injective (a : ℤ) (b : Fin 2) : Function.Injective (side a b) := by
  suffices Function.Involutive (side a b) from this.injective
  intro x
  funext i
  by_cases hb : b = 0
  · simp [side,hb]
  by_cases hi : i = 0 <;> simp [side,hb,axisReflection,hi]

structure Strip (r n : ℕ) (a : ℤ) (E : Finset Site) : Prop where
  large : 2 ≤ n
  size : n ≤ r
  outer : E ⊆ band r
  slab : ∀ x ∈ E, ((r/n : ℕ) : ℤ) ≤ x 0 - a ∧ x 0 - a ≤ 2 * ((r/n : ℕ) : ℤ)

namespace Strip

theorem near (h : Strip r n a E) (b c : Fin 2) {x y : Site}
    (hx : x ∈ E) (hy : y ∈ E) :
    side a c y - side a b x ∈ box (2*(3*r)) := by
  rw [box_mem_iff]
  intro i
  rw [Pi.sub_apply]
  by_cases hi : i = 0
  · have hb := (floor_geometry h.large h.size).2.1
    have hs := h.slab _ hx
    have ht := h.slab _ hy
    by_cases hc : c = 0 <;> by_cases hd : b = 0 <;>
      simp [side, hc, hd, hi, axisReflection] <;> omega
  · have hs := (box_mem_iff _ _).mp (Finset.mem_sdiff.mp (h.outer hx)).1 i
    have ht := (box_mem_iff _ _).mp (Finset.mem_sdiff.mp (h.outer hy)).1 i
    have he (k : Fin 2) (z : Site) : side a k z i = z i := by
      by_cases hk : k = 0 <;> simp [side, hk, axisReflection, hi]
    rw [he, he]
    omega

theorem far (h : Strip r n a E) {b c : Fin 2} (hbc : b ≠ c)
    {x : Site} (hx : x ∈ E) : side a c x - side a b x ∉ box (r/n) := by
  intro he
  have hs := h.slab _ hx
  have ht := (box_mem_iff _ _).mp he 0
  have hb := (floor_geometry h.large h.size).1
  by_cases hc : c = 0 <;> by_cases hd : b = 0 <;>
    simp [side, hc, hd, axisReflection] at ht <;> omega

theorem count (h : Strip r n a E) : E.card ≤ (r/n+1) * (6*r+1)^2 := by
  let L (i : Fin 3) : Finset ℤ := if i = 0 then
    Finset.Icc (a+((r/n:ℕ):ℤ)) (a+2*((r/n:ℕ):ℤ)) else
    Finset.Icc (-(3*(r:ℤ))) (3*(r:ℤ))
  have hs : E ⊆ Fintype.piFinset L := by
    intro x hx
    refine Fintype.mem_piFinset.mpr fun i => ?_
    unfold L
    split
    next hi =>
      rw [Finset.mem_Icc, hi]
      have := h.slab _ hx
      omega
    next =>
      rw [Finset.mem_Icc]
      have := (box_mem_iff _ _).mp (Finset.mem_sdiff.mp (h.outer hx)).1 i
      omega
  refine (Finset.card_le_card hs).trans_eq ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  have hl : (L 0).card = r/n+1 := by
    simp only [L, ite_eq_left rfl, Int.card_Icc]
    generalize r/n = b
    omega
  have ht (i : Fin 3) (hi : i ≠ 0) : (L i).card = 6*r+1 := by
    simp only [L, ite_eq_right hi, Int.card_Icc]
    omega
  rw [hl, ht 1 (by decide), ht 2 (by decide)]
  ring

abbrev Label (E : Finset Site) := ↥E × Fin 2

theorem card_mul (h : Strip r n a E) :
    (n:ℝ) * Fintype.card (Label E) ≤ 16 * (((2*(3*r) : ℕ) : ℝ)^3) := by
  obtain ⟨hb,hr,hb',_⟩ := floor_geometry h.large h.size
  have hc : n * Fintype.card (Label E) ≤ 16 * (2*(3*r))^3 := by
    change n * Fintype.card (↥E × Fin 2) ≤ _
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    calc
      _ ≤ n * (2*(r/n) * (2*(2*(3*r)))^2 * 2) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (h.count.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))))
      _ = 16 * (n*(r/n)) * (2*(3*r))^2 := by ring
      _ ≤ 16 * (2*(3*r)) * (2*(3*r))^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  exact_mod_cast hc

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection
end
