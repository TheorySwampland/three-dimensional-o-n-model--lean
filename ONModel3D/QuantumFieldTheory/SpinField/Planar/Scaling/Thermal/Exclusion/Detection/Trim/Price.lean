module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Two concentric cuts recover exactly the punctured free volume;
the ratio of their partition functions costs a uniform constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Trim

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (crossing mem_crossing crossing_disjoint crossing_ends box_subset)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap (punctured)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Wall (Observable vacuum)
open Delete.Source (density density_nonneg free far)

variable {t L : ℕ}

private theorem two_cuts (h : t < L) :
    crossing (box (4 * L) \ box (4 * t)) = Door.cuts t ∪ Door.cuts L := by
  ext f
  have hi : f.1 ∈ box (4*t) ∨ target f ∈ box (4*t) →
      f.1 ∈ box (4*L) ∧ target f ∈ box (4*L) := by
    intro he
    have hs := box_subset (by omega : 4*t+1 ≤ 4*L)
    by_cases hc : f ∈ crossing (box (4*t))
    · exact ⟨hs (crossing_ends hc).1, hs (crossing_ends hc).2⟩
    · rw [mem_crossing] at hc
      have hb := box_subset (by omega : 4*t ≤ 4*L)
      exact ⟨hb (by tauto),hb (by tauto)⟩
  by_cases hm : f.1 ∈ box (4*t) ∨ target f ∈ box (4*t)
  · simp [Door.cuts,mem_crossing,(hi hm).1,(hi hm).2,or_comm]
  · simp [Door.cuts,mem_crossing,(not_or.mp hm).1,(not_or.mp hm).2]

private theorem separated (h : 2*t ≤ L) (x : Site) (hx : x ∈ Door.rim t)
    (y : Site) (hy : y ∈ Door.rim L) : (t : ℝ) ≤ ‖x - y‖ := by
  have h' : 2 * (t : ℝ) ≤ L := by exact_mod_cast h
  linarith only [h', (Door.mem_rim.mp hx).2, (Door.mem_rim.mp hy).1,
    norm_sub_norm_le y x, norm_sub_rev x y]

theorem price (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {t L : ℕ}, 1 ≤ t → 2*t ≤ L → ∀ σ,
      density (4*t) σ * density (4*L) σ ≤
        C * Door.factor (XY.freeState betaChi) (crossing (box (4*L) \ box (4*t))) σ := by
  obtain ⟨C, _, hu⟩ := Door.uniform_separated ht 5 (by norm_num)
  refine ⟨Real.exp (2*C), Real.exp_pos _, ?_⟩
  intro t L ht hL σ
  have hp : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hd : Disjoint (Door.rim t) (Door.rim L) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have hh := separated hL x hx x hy
    rw [sub_self, norm_zero] at hh
    exact hp.not_ge hh
  have hc := hu t hp 0 (Door.rim t) (Door.rim L)
    (fun x hx => by rw [sub_zero]; exact (Door.mem_rim.mp hx).2) (separated hL)
  have hm := Door.mass_upper free_at_chi (Door.cuts_rim ht)
    (Door.cuts_rim (show 1 ≤ L by omega)) hd hc
  let ν := XY.freeState betaChi
  have h₀ := Door.mass_pos ν (Door.cuts t)
  have h₁ := Door.mass_pos ν (Door.cuts L)
  have h₂ := Door.mass_pos ν (Door.cuts t ∪ Door.cuts L)
  rw [two_cuts (by omega : t < L)]
  change Door.tilt (Door.cuts t) σ / Door.mass ν (Door.cuts t) *
    (Door.tilt (Door.cuts L) σ / Door.mass ν (Door.cuts L)) ≤
    Real.exp (2*C) * (Door.tilt _ σ / Door.mass ν _)
  have hj : Disjoint (Door.cuts t) (Door.cuts L) := crossing_disjoint (by omega)
  rw [div_mul_div_comm, ← Door.tilt_union hj, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos h₀ h₁) h₂]
  refine (mul_le_mul_of_nonneg_left hm (Door.tilt_pos _ σ).le).trans_eq ?_
  ring

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
