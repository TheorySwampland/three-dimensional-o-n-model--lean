module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Growth
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Parity
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Norm
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.FirstWeight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Cubic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center

/-! Pass the odd-channel estimate from a single transverse mirror
to the closed prediction wall. Only at the intermediate estimates
is the magnetic ratio bounded by a power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open MeasureTheory Filter QuantumFieldTheory.SpinField
open Synchronous (Reading)
open Planar.Scaling.Thermal.Detect (Row prediction freeCube)
open Planar.Scaling.Thermal.Detect.Displacement.Report (rotate_prediction)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Stress.Fixed.Construction.Displacement.Report (swap swap_flip swap_mem)
open Planar.Stress.Fixed.Construction.Displacement.Odd (Parity)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped ENNReal

/-- The mirror normal is the third coordinate, transverse to the
first-coordinate reflection. A sixth moment suffices in the first box. -/
def MirrorPower (β : ℝ) (ν : Law) (b : Bool) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ X : Reading,
    Signed b 0 X → DependsOn X (box r : Set Site) → ∀ n : ℕ, 4*r ≤ n →
      mirror ν X n ≤ C * weight ν b r n * moment (freeCube β (2*r)) 6 X

/-- Once transferred to the wall the bound applies in every direction. -/
def WallPower (β : ℝ) (ν : Law) (b : Bool) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ (d : Fin 3) (X : Reading),
    Signed b d X → DependsOn X (box r : Set Site) → ∀ n : ℕ, 2*r ≤ n →
      prediction β X n ≤ C * weight ν b r n * moment (freeCube β (2*r)) 6 X

variable {β : ℝ} {ν : Law} {b : Bool} {d : Fin 3} {X : Reading} {r : ℕ}

private def rotated (d : Fin 3) (X : Reading) : Reading :=
  ⟨fun σ => X (σ ∘ swap d), X.continuous.comp (continuous_pi fun _ => continuous_apply _)⟩

private theorem rotated_signed (hs : Signed b d X) : Signed b 0 (rotated d X) := by
  refine ⟨fun σ τ he => hs.spin (σ ∘ swap d) (τ ∘ swap d) fun t => he _, fun h σ => ?_⟩
  have hh := hs.space h (σ ∘ swap d)
  rw [← Parity.axial_point] at hh ⊢
  exact (congrArg X (funext fun x => congrArg σ (swap_flip d x))).trans hh

private theorem rotated_moment (β : ℝ) (d : Fin 3) (X : Reading) (r : ℕ) :
    moment (freeCube β r) 6 (rotated d X) = moment (freeCube β r) 6 X := by
  have he : signedPermutation (Equiv.swap 0 d) (Planar.Stress.direction ∘ fun _ => true) = swap d := by
    funext x j
    simp [signedPermutation, swap, Planar.Stress.direction]
  have h := Planar.Stress.Fixed.integral_signedPermutation
    (Planar.Scaling.Thermal.Detect.freeCube_cubic (β := β) r)
    (Equiv.swap 0 d) (fun _ => true) (X.continuous.abs.pow 6).measurable
  rw [he] at h
  have h6 : (6:ℝ≥0∞) = ((6:ℕ):ℝ≥0∞) := by norm_num
  rw [h6,Reverse.moment_eq _ _ (by decide : 0 < 6),Reverse.moment_eq _ _ (by decide : 0 < 6)]
  exact congrArg (fun y : ℝ => y ^ (((6:ℕ):ℝ)⁻¹)) h

private theorem start_le (β : ℝ) (X : Reading) (hr : 0 < r) :
    prediction β X r ≤ moment (freeCube β r) 6 X := by
  refine (Planar.Scaling.Thermal.Detect.prediction_le_integral hr X.continuous.measurable
    (X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).trans ?_
  have he := Reverse.moment_pow (freeCube β r) X Nat.one_pos
  simp only [pow_one] at he
  rw [← he]
  exact Reverse.moment_mono _ _ (by norm_num)

theorem MirrorPower.wall [NonGaussian.IsBoundaryPhase β] (hm : MirrorPower β ν b)
    (hν : Row β ν) (ha : Determinant.AxialPower β) : WallPower β ν b := by
  obtain ⟨C,hC,h⟩ := hm
  obtain ⟨M,hM⟩ := growth hν.free ha
  obtain ⟨K,hK,hk⟩ := Transfer.first_weighted (by norm_num : (0:ℝ) ≤ 7/4)
  let A := max C (M * (2:ℝ)^(7/4:ℝ))
  have hA : 0 < A := hC.trans_le (le_max_left ..)
  refine ⟨K*M*A,mul_pos (mul_pos hK hM.pos) hA,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with r hr hr' d X hs hx n hn
  let Y := rotated d X
  have hy : DependsOn Y (box r : Set Site) := fun _ _ he => hx fun t ht => he _ (swap_mem d ht)
  let B := moment (freeCube β (2*r)) 6 Y
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let w (j : ℕ) := A * weight ν b r j * B
  have hw (j : ℕ) (_ : 2*r ≤ j) (hj : j ≤ n) :
      w j ≤ M * ((n:ℝ)/j)^(7/4:ℝ) * w n := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hM.bound b r j n (by omega) hj) hA.le) hB).trans_eq ?_
    unfold w
    ring
  have hi : prediction β Y (2*r) ≤ w (2*r) := by
    have he := hM.double b r hr'
    rw [weight_self hν.free b hr'] at he
    refine (start_le β Y (by omega : 0 < 2*r)).trans (le_mul_of_one_le_left hB ?_)
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (weight_nonneg ..))
  have hb (j : ℕ) (hj : 2*(2*r) ≤ j) (_ : j ≤ n) : mirror ν Y j ≤ w j :=
    (hr Y (rotated_signed hs) hy j (by omega)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (weight_nonneg ..)) hB)
  have hf := hk hν (by omega : 1 ≤ 2*r) hn Y.continuous
    (hy.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega : r ≤ 2*r)))) hw hi hb
  rw [← rotate_prediction d X.continuous.measurable, ← rotated_moment β d]
  exact hf.trans_eq (by unfold w B Y; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
