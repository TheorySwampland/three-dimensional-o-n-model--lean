module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Definition

/-! Thickened parallel layers for the weight in xy-cft/kelvin/weighted.
The layers on both sides of a stopping plane are included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate

open Finset
open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side level)
open Planar.Scaling.Endpoint (layer layer_distance)
open Planar.IntegerCharge.Growth.Stop (sink depth)
open PhaseDiagram.Pressure (box_mem_iff)

variable {R d : ℕ} {x z : Site} {e : Side}

/-- A layer at fixed unsigned distance has at most two copies of the
two-dimensional cross section. -/
theorem depth_card (R : ℕ) (e : Side) (k : ℕ) :
    ((box (2*R)).filter fun x => depth R e x = k).card ≤ 2 * (4*R+1)^2 := by
  let P := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-((2*R:ℕ):ℤ)) ((2*R:ℕ):ℤ))
  have hc : ((univ : Finset Bool) ×ˢ P).card = 2 * (4*R+1)^2 := by
    rw [card_product, card_univ, Fintype.card_bool]
    simp only [P, Fintype.card_piFinset, Int.card_Icc, Fin.prod_const]
    congr 2
    omega
  rw [← hc]
  let tag (x : Site) : Bool := decide (x e.1 ≤ level 0 R e)
  refine Finset.card_le_card_of_injOn (fun x : Site => (tag x, x ∘ e.1.succAbove)) ?_ ?_
  · intro x hx
    refine mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩
    exact mem_Icc.mpr ((box_mem_iff x _).mp (mem_filter.mp hx).1 _)
  intro x hx y hy he
  obtain ⟨hxy,ht⟩ := Prod.mk.inj he
  funext i
  by_cases hi : i = e.1
  · subst i
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    unfold depth at hx' hy'
    have ht' : x e.1 ≤ level 0 R e ↔ y e.1 ≤ level 0 R e := by simpa [tag] using hxy
    omega
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
  exact congrFun ht j

theorem depth_eq (e : Side) (hx : x ∈ box R) :
    depth R e x = layer R e x + 1 := by
  have h := layer_distance e hx
  rw [← Int.natCast_natAbs] at h
  unfold depth
  omega

theorem depth_add (R : ℕ) (e : Side) (x : Site) (hz : z ∈ box d) :
    depth R e (x+z) ≤ depth R e x + d := by
  have h := (box_mem_iff z _).mp hz e.1
  simp only [depth, Pi.add_apply]
  omega

theorem add_mem (hx : x ∈ box R) (hz : z ∈ box d) (hd : d ≤ R) :
    x + z ∈ box (2*R) := by
  refine (box_mem_iff _ _).mpr fun i => ?_
  have h := (box_mem_iff x _).mp hx i
  have h' := (box_mem_iff z _).mp hz i
  rw [Pi.add_apply]
  omega

theorem norm_origin (hx : 4 * depth R e x ≤ R) : (R:ℝ) / 8 ≤ ‖x‖ := by
  have h : R ≤ 8 * (x e.1).natAbs := by
    simp only [depth, level, Pi.zero_apply, zero_add] at hx
    split at hx <;> omega
  have hh : (R:ℝ) ≤ 8 * ((x e.1).natAbs : ℝ) := by exact_mod_cast h
  refine le_trans ?_ (norm_le_pi_norm x e.1)
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  linarith only [hh]

theorem norm_sink (hx : x ∈ box (2*R)) : (R:ℝ) / 8 ≤ ‖x - sink R‖ := by
  have h : R ≤ ((x - sink R) 0).natAbs := by
    have hh := (box_mem_iff x _).mp hx 0
    rw [Pi.sub_apply, sink, Pi.single_eq_same]
    omega
  have hh : (R:ℝ) ≤ (((x - sink R) 0).natAbs : ℝ) := Nat.cast_le.mpr h
  refine le_trans ?_ (norm_le_pi_norm (x - sink R) 0)
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  linarith only [hh, Nat.cast_nonneg (α := ℝ) R]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Plate
end
