module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice

/-! For the deletion in Fl12 the entire band of changed bonds can serve
as the separating set. Cover the smaller side of each gap separately,
at the two radii R and K R. No count grows with the width of the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open Stress.Fixed.Construction.WallGate
open Ring.Lattice (band mem_band band_subset)
open Current (standardCurvature)

variable {K R : ℕ} {S T : Finset Site} {C : ℝ}

/-- Both protected regions, including the whole infinite exterior. -/
def ends (K R : ℕ) : Set Site := {x | ‖x‖ ≤ (R : ℝ) ∨ 2 * (K : ℝ) * R ≤ ‖x‖}

def outer (Λ : Finset Site) (K R : ℕ) : Finset Site :=
  Λ.filter fun x => 2 * (K : ℝ) * R ≤ ‖x‖

def observed (Λ : Finset Site) (K R : ℕ) : Finset Site :=
  box R ∪ outer Λ K R

theorem mem_observed {Λ : Finset Site} {x : Site} (h : x ∈ Λ) :
    x ∈ observed Λ K R ↔ x ∈ ends K R := by
  simp [observed, outer, ends, Critical.mem_box_norm, h]

theorem disjoint (hK : 1 ≤ K) (hR : 1 ≤ R) (Λ : Finset Site) :
    Disjoint (observed Λ K R) (band K R) := by
  have hr : (0 : ℝ) < R := by positivity
  have hk : (0 : ℝ) < K := by positivity
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  rcases Finset.mem_union.mp hx with hi | ho
  · linarith only [hr, Critical.mem_box_norm.mp hi, (mem_band.mp hy).1]
  · have hb := Critical.mem_box_norm.mp (band_subset K R hy)
    rw [Nat.cast_mul] at hb
    linarith only [mul_pos hk hr, hb, (Finset.mem_filter.mp ho).2]

/-- A bound at just one cylinder radius suffices for one gap. -/
theorem collar (hR : 10 ≤ R) (hC : 0 ≤ C) (hc : standardCurvature (R / 5) ≤ C)
    (hs : S ⊆ box R) (ht : ∀ x ∈ T, 2 * (R : ℝ) ≤ ‖x‖) (Λ : Finset Site) :
    Angle.UniformCross Λ S T ((11 : ℝ) ^ 3 * (6 * C)) := by
  let r := R / 5
  have hr : 2 ≤ r := by unfold r; omega
  have hu (i : ↥(S.image (Angle.Patch.index 0 r))) :
      Angle.UniformCross Λ T (Angle.Patch.piece S 0 r i) (6 * C) := by
    obtain ⟨x, hx, hclose⟩ := Angle.Patch.center i
    have hdist (y : Site) (hy : y ∈ T) : y - x ∉ box (4 * r) := by
      have hx' := Critical.mem_box_norm.mp (hs (Angle.Patch.subset i hx))
      have hm : ((4 * r : ℕ) : ℝ) < R := by
        exact_mod_cast (show 4 * r < R by unfold r; omega)
      intro he
      linarith only [ht y hy, hx', norm_sub_norm_le y x, Critical.mem_box_norm.mp he, hm]
    intro t hpos
    exact (Angle.uniformCross_swap
      (Current.Twist.annulus r hr x Λ _ _ hclose hdist) t hpos).trans
        (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hcard : (Fintype.card ↥(S.image (Angle.Patch.index 0 r)) : ℝ) ≤ (11 : ℝ)^3 := by
    have hbox (x : Site) (hx : x ∈ S) : x - 0 ∈ box (5 * (r+1)) := by
      rw [sub_zero]
      exact Angle.box_le_box (by unfold r; omega : R ≤ 5 * (r+1)) (hs hx)
    exact_mod_cast Angle.Patch.count hbox
  have h := Angle.uniformCross_cover _ Angle.Patch.subset (Angle.Patch.cover 0 r) hu
  exact fun t ht' => (Angle.uniformCross_swap h t ht').trans
    (mul_le_mul_of_nonneg_right hcard (by positivity))

/-- Combined response of both endpoint records against all sites of
the modified annulus. Only two critical cylinder curvatures occur. -/
theorem two_collars (hK : 1 ≤ K) (hR : 10 ≤ R) (hC : 0 ≤ C)
    (hi : standardCurvature (R / 5) ≤ C) (ho : standardCurvature (K * R / 5) ≤ C)
    (Λ : Finset Site) :
    Angle.UniformCross Λ (observed Λ K R) (band K R) (2 * (11 ^ 3 * (6 * C))) := by
  have hi' := Angle.uniformCross_swap
    (collar (T := band K R) hR hC hi (Finset.Subset.refl (box R))
      (fun _ hx => (mem_band.mp hx).1) Λ)
  have hKR := hR.trans (Nat.le_mul_of_pos_left R hK)
  have ho' := collar hKR hC ho (band_subset K R)
    (T := outer Λ K R) (fun _ hx => by
      rw [Nat.cast_mul, ← mul_assoc]
      exact (Finset.mem_filter.mp hx).2) Λ
  let U : Bool → Finset Site := fun i => if i then outer Λ K R else box R
  have hs (i) : U i ⊆ observed Λ K R := by
    cases i
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hu (x) (hx : x ∈ observed Λ K R) : ∃ i, x ∈ U i := by
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hc (i) : Angle.UniformCross Λ (band K R) (U i) (11 ^ 3 * (6 * C)) := by
    cases i
    · exact hi'
    · exact ho'
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    Angle.uniformCross_swap (Angle.uniformCross_cover U hs hu hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
