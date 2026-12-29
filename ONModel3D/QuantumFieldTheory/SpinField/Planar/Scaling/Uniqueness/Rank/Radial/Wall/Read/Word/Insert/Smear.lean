module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Cut
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Vanishing on all dipole configurations passes to every smooth
separated dipole. In the other direction, a single sequence of common
nonnegative windows suffices at each point word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {n : ℕ}

local notation "rad" => Thermal.Bond.width

open Stress.Insertion.Radial (state Good)
open Thermal.Dose.Neutral.Fourier (Cut)
variable {x : space Q Δ}

def Silent (x : space Q Δ) (k : ℕ) : Prop :=
  ∀ a : Label k, ∀ {g : Fin (2*(k+1)) → RealTest} (hg : Valid g),
    (∀ i z, 0 ≤ g i z) → ⟪x,vectorize Q Δ (item a.q hg)⟫_ℝ = 0

theorem silent (hc : (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ))
    (hz : ∀ a : Label k, ⟪x,a.read (normalizedKernel Q) Δ⟫_ℝ = 0) : Silent x k := by
  intro a g hg _
  let w := fun y : Config 2 (2*(k+1)) => ∏ i, g i (y i)
  let K := normalizedKernel Q
  let F := fun l : Spin.Color (2*(k+1)) => fun y =>
    (product a.q l).re • w y • state (magneticExtension K) Δ l y
  have hi (l) : Integrable (F l) := (integrable hc l hg).smul (product a.q l).re
  have hsum : vectorize Q Δ (item a.q hg) = ∫ y, ∑ l, F l y := by
    rw [vectorize_item hc,integral_finsetSum _ fun l _ => hi l]
    exact Finset.sum_congr rfl fun l _ => (integral_smul _ _).symm
  rw [hsum,← integral_inner (integrable_finsetSum _ fun l _ => hi l)]
  have he (y : Config 2 (2*(k+1))) : ∑ l, F l y = w y • cosine K Δ y a.q := by
    rw [cosine,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  change ⟪x,∑ l, F l y⟫_ℝ = 0
  rw [he,real_inner_smul_right]
  by_cases hy : w y = 0
  · rw [hy,zero_mul]
  have hm : Good y := hg.good (fun i => subset_tsupport _
    (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _))))
  exact mul_eq_zero_of_right _ (hz ⟨y,hm,a.q,a.neutral⟩)

theorem Silent.point (hs : Silent x k)
    (hc : (magneticExtension (normalizedKernel Q)).IsConformal (fun _ => Δ))
    (a : Label k) : ⟪x,a.read (normalizedKernel Q) Δ⟫_ℝ = 0 := by
  choose g hg hp ht using fun i : ℕ =>
    approximate hc a (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  have he : Tendsto (fun i => vectorize Q Δ (item a.q (hg i))) atTop
      (𝓝 (a.read (normalizedKernel Q) Δ)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_eq_norm,vectorize_item hc]
    exact (ht i).le
  exact tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℝ) he)
    (tendsto_const_nhds.congr fun i => (hs a (hg i) (hp i)).symm)

variable {a : Label (k+1)} {G : Fin (2*(k+1)+2) → RealTest}

theorem rest_nonneg (c : Cut a) (hp : ∀ i z, 0 ≤ G i z) :
    ∀ i z, 0 ≤ rest c G i z := fun _ _ => hp _ _

theorem pair_nonneg (c : Cut a) (hp : ∀ i z, 0 ≤ G i z) :
    ∀ i z, 0 ≤ pair c G i z := by
  intro i z
  fin_cases i <;> exact hp _ z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
