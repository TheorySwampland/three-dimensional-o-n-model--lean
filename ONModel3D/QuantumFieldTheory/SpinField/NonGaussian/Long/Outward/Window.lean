module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Triangle

/-! The two residence boxes and a third box of ordinary endpoints.
The fourth site is at the origin by translation. All relative legs
are in one annulus with a fixed multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open Filter MeasureTheory Threshold Bridge
open ResidencePower (near far shell shell_subset shell_le extent cross)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card box_mem_iff)
open Encounter (mem_cube)
open scoped Classical

def ringSites (L R : ℕ) := (box (L*R)).filter fun x => (R:ℝ) ≤ ‖x‖

def span (B : ℕ) := 2 * extent (B+2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B R L : ℕ} {x y b : Site}

theorem mem_ring : x ∈ ringSites L R ↔ (R:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ (L:ℝ) * R := by
  rw [ringSites,Finset.mem_filter,Critical.mem_box_norm,Nat.cast_mul,and_comm]

theorem ring_volume (L : ℕ) (hR : 0 < R) :
    ((ringSites L R).card:ℝ) ≤ (2*(L:ℝ)+1)^3 * (R:ℝ)^3 := by
  have h : (ringSites L R).card ≤ (box (L*R)).card := Finset.card_filter_le _ _
  rw [box_card] at h
  rw [← mul_pow]
  exact_mod_cast h.trans (Nat.pow_le_pow_left (show 2*(L*R)+1 ≤ (2*L+1)*R by
    rw [add_mul,one_mul,mul_assoc]; omega) 3)

theorem norm_of_coord (h : R ≤ (x 0).natAbs) : (R:ℝ) ≤ ‖x‖ := by
  refine (Nat.cast_le.mpr h).trans ?_
  simpa [Int.norm_eq_abs] using norm_le_pi_norm x 0

theorem shell_mem (hx : x ∈ shell B R) : x ∈ ringSites (span B) R := by
  refine mem_ring.mpr ⟨norm_of_coord (shell_le hx),?_⟩
  have ht : extent B ≤ span B := by unfold span extent; omega
  rw [← Nat.cast_mul]
  exact (Critical.mem_box_norm.mp (shell_subset B R hx)).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ ht))

theorem sink_mem (hb : b ∈ far (B+2) R) : b ∈ ringSites (span B) R := by
  have hh := Finset.mem_union_right (near R) hb
  refine mem_ring.mpr ⟨norm_of_coord (shell_le hh),?_⟩
  rw [← Nat.cast_mul]
  exact (Critical.mem_box_norm.mp (shell_subset (B+2) R hh)).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))

theorem neg_mem (hx : x ∈ ringSites L R) : -x ∈ ringSites L R := by
  rwa [mem_ring,norm_neg,← mem_ring]

private theorem diff_mem {u v : Site} (hu : u ∈ box (extent (B+2)*R))
    (hv : v ∈ box (extent B*R)) (hd : R ≤ ((u-v) 0).natAbs) :
    u-v ∈ ringSites (span B) R := by
  have ht : extent B ≤ extent (B+2) := by unfold extent; omega
  have hn := (Critical.mem_box_norm.mp hv).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right R ht))
  refine mem_ring.mpr ⟨norm_of_coord hd,(norm_sub_le u v).trans ?_⟩
  rw [span,Nat.cast_mul,Nat.cast_two,mul_assoc,← Nat.cast_mul,two_mul]
  exact add_le_add (Critical.mem_box_norm.mp hu) hn

theorem cross_mem (hx : x ∈ near R) (hy : y ∈ far B R) :
    y-x ∈ ringSites (span B) R := by
  have ht : extent B ≤ extent (B+2) := by unfold extent; omega
  have hm := shell_subset B R (Finset.mem_union_right _ hy)
  refine diff_mem ?_ (shell_subset B R (Finset.mem_union_left _ hx))
    ((Nat.le_add_left _ _).trans (cross hx hy).1)
  rw [Critical.mem_box_norm]
  exact (Critical.mem_box_norm.mp hm).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right R ht))

theorem sink_sub_mem (hb : b ∈ far (B+2) R) (hx : x ∈ shell B R) :
    b-x ∈ ringSites (span B) R := by
  refine diff_mem (shell_subset (B+2) R (Finset.mem_union_right _ hb)) (shell_subset B R hx) ?_
  have h := mem_cube.mp hb 0
  rw [Pi.single_eq_same] at h
  have ht := (box_mem_iff _ _).mp (shell_subset B R hx) 0
  rw [show extent B * R = B*(5*R)+5*R by unfold extent; ring] at ht
  rw [add_mul] at h
  rw [Pi.sub_apply]
  omega

theorem closer (hν : IsFreeBoundaryState betaChi ν) (hb : b ∈ far (B+2) R)
    (hy : y ∈ far B R) : twoPoint ν b ≤ twoPoint ν (b-y) := by
  refine (twoPoint_le_axial hν b 0).trans (Charge.twoPoint_axis_le hν ?_)
  have hb' := mem_cube.mp hb
  have hy' := mem_cube.mp hy
  have h₀ := hb' 0
  have h₁ := hb' 1
  have h₂ := hb' 2
  have g₀ := hy' 0
  have g₁ := hy' 1
  have g₂ := hy' 2
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),add_mul] at h₀ h₁ h₂ g₀ g₁ g₂
  simp only [Fin.sum_univ_three,Pi.sub_apply]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
