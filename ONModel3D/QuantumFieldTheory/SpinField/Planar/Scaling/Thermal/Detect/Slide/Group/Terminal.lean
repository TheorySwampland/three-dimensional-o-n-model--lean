module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Bound

/-! The terminal mirror along a sequence of rows. Reflection positivity
leaves the small central mirror norm and a bounded square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Stress.Fixed.Shell.Slide.Group
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology
open Critical (mem_box_norm)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

variable {n r d : ℕ → ℕ} {B : ℕ → Arm → Block} {Z : ℕ → Observable}

theorem terminal (hν : ∀ j, Row (θ j) (μ j)) (hm : MixedBound)
    (ht : Trial θ μ n r Z) (hd : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (d j : ℝ))
    (hs : ∀ᶠ j in atTop, Frame (n j) (d j) 2 (n j / 4 : ℕ) true (B j) Empty) :
    Tendsto (fun j => raw (μ j) (Z j) (word (θ j) (μ j) (B j))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := uniform hν hm ht hd hs
  have hlim : Tendsto (fun j => mirror (μ j) (Z j) (n j / 4) * Real.sqrt C) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.vanishes.mul_const (Real.sqrt C)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hs,hb,small_div ht.large ht.small (by decide : 0 < 4)] with j hj hbj hsmall
  let t := n j / 4
  have hx : Local (lower 2 (t : ℤ)) (Z j) := by
    refine ⟨.of_continuous (ht.continuous j),(box (r j) : Set Site),
      (box _).finite_toSet,?_,ht.support j⟩
    intro x hxx
    exact ((box_mem_iff _ _).mp hxx 2).2.trans (by exact_mod_cast hsmall.le)
  have hy : Local (upper 2 (t : ℤ)) (word (θ j) (μ j) (B j)) := by
    obtain ⟨A,hA⟩ := finite_word (μ j) (B j)
    refine Local.of_finite (.of_continuous (continuous_word _ _)) hA (depends_word _ _ ?_)
    intro k x hx
    have hxx : (t : ℤ) + d j ≤ x 2 := hj.block k x hx
    change (t : ℤ) ≤ x 2
    omega
  have he : marked Empty (Z j) (word (θ j) (μ j) (B j)) = word (θ j) (μ j) (B j) := by
    funext σ
    simp [marked]
  rw [he] at hbj
  have hsq : pair (μ j) 2 (t : ℤ) (Z j) (Z j) ≤ (mirror (μ j) (Z j) t)^2 := by
    unfold pair raw Slide.flip Normal.reflect
    rw [Normal.axis_mirror]
    exact (le_max_left _ _).trans_eq Real.sq_sqrt'.symm
  apply le_of_sq_le_sq _ (mul_nonneg (mirror_nonneg _ _ _) (Real.sqrt_nonneg _))
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hC.le]
  exact (pair_sq_le (hν j).reflected le_rfl hx hy).trans
    (mul_le_mul hsq hbj (hy.nonneg (hν j).reflected le_rfl) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
end
