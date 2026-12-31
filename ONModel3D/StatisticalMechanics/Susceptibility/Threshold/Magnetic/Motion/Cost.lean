module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion.Window
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Mirror

/-! Use a single starting cube for both positions of the pair and for
each window by itself. Oddness of the total degree is enough. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion

open MeasureTheory Filter QuantumFieldTheory.SpinField
open Planar.Stress.Fixed Planar.Stress.Fixed.Construction
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Stress.Fixed.Construction.Displacement.Posterior (Local)
open Planar.Scaling.Thermal
open Detect (Row freeCube)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide
open scoped Topology ENNReal

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r l R n s a b : ℕ} {i : Fin 2} {u : Site}

open Synchronous (Reading)
open Direction (moment MirrorPower Signed)

theorem shifted_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a : ℕ)
    (i : Fin 2) : Local (r+l) ((side ν r l i)^a) :=
  (power_local ν r i a).translate ((top_mem i).mpr (offset_mem l))

theorem local_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    Local (r+l) (pair ν r l a b) :=
  (shifted_local ν r l a 0).mul (shifted_local ν r l b 1)

private def placed (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r l a : ℕ) (i : Fin 2) : Reading :=
  ⟨(side ν r l i)^a, (power_continuous ν r i a).comp
    (continuous_shift (top i (offset l)))⟩

private theorem placed_neg (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a : ℕ)
    (i : Fin 2) (σ τ : SpinConfiguration 2) (he : ∀ x, (τ x).val = -(σ x).val) :
    placed ν r l a i τ = (-1:ℝ)^a * placed ν r l a i σ := by
  let f := (top i (offset l) + ·)
  have h := window_neg ν r i (σ ∘ f) (τ ∘ f) fun x => he _
  change (window ν r i (τ ∘ f))^a = _ * (window ν r i (σ ∘ f))^a
  rw [h, ← mul_pow, neg_one_mul]

private theorem placed_signed (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l : ℕ)
    (ho : Odd (a+b)) : Signed false 0 (placed ν r l a 0 * placed ν r l b 1) := by
  refine ⟨fun σ τ he => ?_, by simp⟩
  simp only [ContinuousMap.mul_apply, placed_neg ν r l _ _ σ τ he]
  rw [mul_mul_mul_comm, ← pow_add, ho.neg_one_pow, neg_one_mul]

private def constant (n : ℕ) : ℝ := (fee n 6)^((12:ℝ)⁻¹)

private theorem placed_le (hν : Row β ν) (hr : 1 ≤ r) (hl : r+l ≤ R)
    (ha : a ≤ n) (i : Fin 2) :
    moment (freeCube β (2*R)) (2*6) (placed ν r l a i) ≤ constant n := by
  rw [show (2*6:ℝ≥0∞) = ((12:ℕ):ℝ≥0∞) by norm_num,
    Reverse.moment_eq _ _ (by decide : 0 < 12), constant]
  norm_num only [Nat.cast_ofNat]
  apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) _ (by positivity)
  exact shift_moment hν hr ((top_mem i).mpr (offset_mem l))
    (by omega : r+l ≤ 4*(2*R)) ha i 6

/-- Uniform displacement input for all the windows in a prescribed box.
A zero exponent in either position keeps a single factor. -/
def Cost (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r R s : ℕ) (B : ℝ) : Prop :=
  ∀ l, r+l ≤ R → ∀ a b : ℕ, a ≤ n → b ≤ n → Odd (a+b) →
    mirror ν (pair ν r l a b) (s/2) ≤ B

theorem cost (hν : Row β ν) (ho : MirrorPower β ν false) (n : ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ R : ℕ in atTop, ∀ r s : ℕ, 1 ≤ r → 8*R ≤ s →
      Cost ν n r R s (K * Direction.weight ν false R (s/2)) := by
  obtain ⟨C,hC,h⟩ := ho
  have hp : 0 < constant n := Real.rpow_pos_of_pos (fee_pos n 6) _
  refine ⟨C * (constant n * constant n), by positivity, ?_⟩
  filter_upwards [h] with R hR r s hr hs l hl a b ha hb hodd
  let X := placed ν r l a 0
  let Y := placed ν r l b 1
  have h₀ : DependsOn (X * Y : Reading) (box R : Set Site) :=
    ((local_pair ν r l a b).mono hl).depends
  have h₁ := hR _ (placed_signed ν r l hodd) h₀ (s/2) (by omega)
  have h₂ := (Direction.moment_mul (freeCube β (2*R)) 6 X Y).trans (mul_le_mul
    (placed_le hν hr hl ha 0) (placed_le hν hr hl hb 1) ENNReal.toReal_nonneg hp.le)
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂
    (mul_nonneg hC.le (Direction.weight_nonneg ..))).trans_eq (mul_right_comm ..))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion
end
