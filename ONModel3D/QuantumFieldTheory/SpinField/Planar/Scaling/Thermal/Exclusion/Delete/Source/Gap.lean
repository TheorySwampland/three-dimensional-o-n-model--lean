module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Geometry

/-! A single cut between two nonnegative tests. Both tests can reach
a fixed fraction of the distance to the cut. The estimate uses the
exact integer cut, including when its radius is odd. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Critical.Cut (crossing mem_crossing)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Visible.Cut (boundary)
open Wall (vacuum)
open scoped Topology

variable {r : ℕ} {T : Finset Site}

def far (r : ℕ) : Set Site := {x | 3 * (r : ℝ) ≤ 2 * ‖x‖}

theorem cut_ends (hr : 1 ≤ r) (f : LatticeBond) (hf : f ∈ crossing (box r)) :
    f.1 ∈ boundary r ∧ target f ∈ boundary r := by
  apply Stress.Fixed.Construction.Visible.Cut.ends hr (D := crossing (box r)) f
  refine Finset.mem_sdiff.mpr ⟨hf, fun hn => ?_⟩
  have he := (Stress.Fixed.Construction.Visible.Cut.mem_edges.mp hn).2
  rcases mem_crossing.mp hf with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact hy (he.mp hx)
  · exact hx (he.mpr hy)

theorem gap (hr : 4 ≤ r) (ht : (T : Set Site) ⊆ far r) :
    ∀ x ∈ boundary r, ∀ y ∈ box (r / 2) ∪ T, (r : ℝ) / 4 ≤ ‖x - y‖ := by
  intro x hx y hy
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  rw [Critical.mem_box_norm, Nat.cast_add, Nat.cast_one] at hx
  rw [Critical.mem_box_norm, Nat.cast_sub (by omega), Nat.cast_one] at hn
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  rcases Finset.mem_union.mp hy with h | h
  · have hm : 2 * (↑(r / 2) : ℝ) ≤ r := by exact_mod_cast Nat.mul_div_le r 2
    linarith only [not_le.mp hn, hm, hr', Critical.mem_box_norm.mp h, norm_sub_norm_le x y]
  · have hm : 3 * (r : ℝ) ≤ 2 * ‖y‖ := ht h
    linarith only [hx, hr', hm, norm_sub_norm_le y x, norm_sub_rev x y]

def free (r : ℕ) := (volumeLaw (N := 2) betaChi (box r) 0 (Stress.Fixed.exterior 0)).toMeasure

def density (r : ℕ) := Cover.density (crossing (box r))

theorem outside (hr : 4 ≤ r) : far r ⊆ (box r : Set Site)ᶜ := by
  intro x hx hn
  have hm : 3 * (r : ℝ) ≤ 2 * ‖x‖ := hx
  linarith only [hm, Critical.mem_box_norm.mp hn, show (0 : ℝ) < r by positivity]

theorem finite (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {r : ℕ} {T : Finset Site}, 4 ≤ r → (T : Set Site) ⊆ far r →
      ∀ X H : Wall.Observable, DependsOn X (box (r / 2) : Set Site) → DependsOn H (T : Set Site) →
      (∀ σ, 0 ≤ X σ) → (∀ σ, 0 ≤ H σ) →
      (∫ σ, X σ * H σ ∂vacuum) ≤ C * (∫ σ, X σ ∂free r) * ∫ σ, density r σ * H σ ∂vacuum := by
  obtain ⟨M,_,h⟩ := Door.uniform_separated ht 5 (by norm_num)
  refine ⟨Real.exp (2 * M), Real.exp_pos _, ?_⟩
  intro r T hr hT X H hx hh hX hH
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hsep := gap hr hT
  have hd : Disjoint (boundary r) (box (r / 2) ∪ T) := by
    refine Finset.disjoint_left.mpr fun x hx ht' => ?_
    have hu := hsep x hx x ht'
    rw [sub_self,norm_zero] at hu
    linarith only [hu,hr']
  have hu := h ((r : ℝ) / 4) (by positivity) 0 (boundary r) (box (r / 2) ∪ T)
    (fun x hx => by
      rw [sub_zero]
      have hm := Critical.mem_box_norm.mp (Finset.mem_sdiff.mp hx).1
      rw [Nat.cast_add, Nat.cast_one] at hm
      linarith only [hm,hr']) hsep
  have hs : DependsOn (fun σ => X σ * H σ) (↑(box (r / 2) ∪ T) : Set Site) := by
    intro σ τ he
    exact congrArg₂ (· * ·) (hx fun _ h => he _ (Finset.mem_union_left _ h))
      (hh fun _ h => he _ (Finset.mem_union_right _ h))
  refine (Door.integral_upper free_at_chi (cut_ends (by omega : 1 ≤ r)) hd hu
    (X.continuous.fun_mul H.continuous) (fun σ => mul_nonneg (hX σ) (hH σ)) hs).trans_eq ?_
  have he := Door.integral_cut_free free_at_chi X.continuous
    (hx.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (Nat.div_le_self r 2))))
    H.continuous (fun σ η => hh fun x h => dite_eq_right (outside hr (hT h)))
  rw [he, mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
end
