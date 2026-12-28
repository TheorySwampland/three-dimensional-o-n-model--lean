module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Wire.Signal

/-! Choose the comparison radii independently of the observed annulus.
One ratio of same-temperature magnetic levels can then serve both of
the punctured tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Length (in_band)
open Length.Weak (level_pos left mem_left)
open Stress.Fixed.Construction.WallGate
open Exclusion.Wall.Response.Vector (outside outside_iff)
open Rewire (annulus failure)
open Classical

variable {β δ : ℝ} {t r L l R N : ℕ}

theorem Wire.restrict (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (hl : 4*(r+1) ≤ l)
    (hR : l ≤ R) (hm : 128*R ≤ L) (hN : L ≤ N)
    (hw : signal (in_band hb).1.le l R N ≤ δ) (hδ : δ ≤ 1/8) :
    Response β (annulus r L) (annulus r L ∩ box (4*(r+1)))
      (annulus r L \ box (L/2-1)) (4*δ) := by
  let E := box N \ box (64*R-1)
  have hd : Disjoint E (box l) := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hx).2 (Angle.box_le_box (by omega : l ≤ 64*R-1) hy)
  have he : outside (64*R) N = region (box N) E := by
    ext i
    simp [E, outside_iff, mem_region, i.property]
  have hi : left l N = region (box N) (box l) := by
    ext i
    simp [mem_left, mem_region]
  unfold signal at hw
  rw [he, hi] at hw
  have ha : annulus r L ⊆ box N := Finset.Subset.trans Finset.sdiff_subset (Angle.box_le_box hN)
  refine (response_of_wire (in_band hb).1.le hb.2 hd hw hδ).swap.restrict
    (in_band hb).1.le hd.symm ha ?_ ?_
  · exact Finset.Subset.trans Finset.inter_subset_right (Angle.box_le_box hl)
  intro x hx
  obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨ha hx,fun hy' =>
    hy (Angle.box_le_box (by omega : 64*R-1 ≤ L/2-1) hy')⟩

theorem failure_le_one (hβ : 0 ≤ β) (t r L : ℕ) : failure β t r L ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Rewire.probability_nonneg hβ _ _)).trans_eq (total hβ _ _)

/-- Pick a common inner radius and a comparison outer radius between
the two observed collars. -/
def MagneticBound (M : ℝ) (d : ℕ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ t r L l R : ℕ, 4*t ≤ r → d ≤ r →
    4*(r+1) ≤ l → l ≤ R → 128*R ≤ L →
    failure β t r L ≤ M * (Length.Weak.level β (64*R) / Length.Weak.level β l)^4

theorem magnetic_bound (ht : Current.BoundedTwist) :
    ∃ M > (0:ℝ), ∃ d : ℕ, MagneticBound M d := by
  obtain ⟨C,hC,d,hf⟩ := finite_bound ht
  obtain ⟨B,hB,hw⟩ := Wire.harmonic ht
  refine ⟨max ((8*B)^4) (C * (4*B)^4), by positivity, d, ?_⟩
  intro β hb t r L l R hr hd hl hR hm
  have hβ := in_band hb
  let f := Length.Weak.level β (64*R) / Length.Weak.level β l
  have hpos : 0 < f := div_pos (level_pos hβ (by omega)) (level_pos hβ (by omega))
  rcases le_total (B * f) (1/8) with h|h
  · obtain ⟨N,hN,hs⟩ := ((eventually_ge_atTop L).and (hw β hb l R (by omega) hR)).exists
    have hu := Wire.restrict hb hl hR hm hN hs h
    refine (hf β hβ.1.le hβ.2 t r L hr hd (by omega) (4*(B*f)) (by positivity) hu).trans ?_
    rw [← mul_assoc 4, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  refine (failure_le_one hβ.1.le t r L).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hpos.le 4)))
  rw [← mul_pow, mul_assoc]
  exact one_le_pow₀ (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
