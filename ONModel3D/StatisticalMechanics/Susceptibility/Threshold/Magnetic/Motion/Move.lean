module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Cost

/-! The displacement estimate acts on a pair before centering. In the
odd sector the whole pair already has mean zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion

open MeasureTheory Filter QuantumFieldTheory.SpinField
open Planar.Stress.Fixed Planar.Stress.Fixed.Construction
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Stress.Fixed.Construction.Displacement.Posterior (Local)
open Planar.Scaling.Thermal hiding rate
open Detect (Row freeCube)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide
open scoped Topology ENNReal

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r l R n s a b : ℕ} {i : Fin 2} {u : Site}

variable {X : Observable} {d : ℕ}

private theorem displace (hν : Row β ν) (hX : Local r X)
    (hr : 8*r ≤ s) (hl : 8*l ≤ s) (hs : 0 < s) (hu : u ∈ box l) :
    mirror ν (skew (slide u X - X)) s ≤
      2 * (3*rate*l/s * mirror ν X (s/2)) := by
  have h := local_sub (hX.translate hu) (hX.mono (Nat.le_add_right r l))
  refine (Detect.Displacement.Fold.mirror_skew hν h (by omega)).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact Detect.Displacement.change_le hν (local_box hX ν) hr hl hs hu

theorem move_cost (hν : Row β ν)
    (hr : r ≤ d) (hs : 8*(r+(d+r)) ≤ s) (hs' : 0 < s) (a b : ℕ) :
    let L := pair ν r (d+r) a b
    let S := pair ν r r a b
    mirror ν (skew S) s ≤ mirror ν (skew L) s +
      2 * (3*rate*r/s * mirror ν L (s/2)) +
      2 * (3*rate*((d+r:ℕ):ℝ)/s * mirror ν S (s/2)) := by
  intro L S
  have hL : Local (r+(d+r)) L := local_pair ..
  have hS : Local (r+r) S := local_pair ..
  have h₁ := local_skew (local_sub ((hL.translate (offset_mem r)).mono (by omega))
    (hL.mono (by omega : r+(d+r) ≤ s)))
  have h₂ := local_skew (local_sub (hS.mono (by omega : r+r ≤ s))
    ((hS.translate (offset_mem (d+r))).mono (by omega)))
  have h₀ := local_skew (hL.mono (by omega : r+(d+r) ≤ s))
  refine (Detect.Displacement.Fold.Dominates.mirror_le (push_dominates ν hr a b) hν s).trans
    ((Detect.Displacement.add_le hν (local_box (h₀.add h₁) ν) (local_box h₂ ν)).trans
      (add_le_add ?_ ?_))
  · exact (Detect.Displacement.add_le hν (local_box h₀ ν) (local_box h₁ ν)).trans
      (add_le_add le_rfl (displace hν hL hs (by omega) hs' (offset_mem r)))
  · rw [← neg_sub, skew_neg, mirror_neg]
    exact displace hν hS (by omega) (by omega) hs' (offset_mem _)

theorem power_cost (hν : Row β ν)
    (hr : 8*r ≤ s) (hl : 8*l ≤ s) (hs : 0 < s) (a : ℕ) (i : Fin 2) :
    mirror ν (skew ((side ν r l i)^a)) s ≤
      2 * (3*rate*l/s * mirror ν ((window ν r i)^a) (s/2)) := by
  have hf : flip ((window ν r i)^a) = (window ν r i)^a := by rw [flip_pow, flip_window]
  rw [show (side ν r l i)^a = slide (top i (offset l)) ((window ν r i)^a) from rfl,
    skew_shift hf]
  exact displace hν (power_local ..) hr hl hs ((top_mem _).mpr (offset_mem _))

private theorem side_origin (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (i : Fin 2) :
    side ν r 0 i = window ν r i := by
  have he : top i (offset 0) = 0 := by
    unfold top
    rw [M_offset]
    simp [offset]
  rw [side, he]
  funext σ
  change window ν r i (σ ∘ ((0:Site) + ·)) = _
  exact congrArg (window ν r i) (funext fun x => congrArg σ (zero_add x))

theorem Cost.single {B : ℝ} (h : Cost ν n r R s B) (hr : r ≤ R) (i : Fin 2)
    (ha : a ≤ n) (ho : Odd a) : mirror ν ((window ν r i)^a) (s/2) ≤ B := by
  fin_cases i
  · simpa only [pair, pow_zero, mul_one, side_origin] using!
      h 0 (by omega) a 0 ha (Nat.zero_le _) (by simpa using ho)
  · simpa only [pair, pow_zero, one_mul, side_origin] using!
      h 0 (by omega) 0 a (Nat.zero_le _) ha (by simpa using ho)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion
end
