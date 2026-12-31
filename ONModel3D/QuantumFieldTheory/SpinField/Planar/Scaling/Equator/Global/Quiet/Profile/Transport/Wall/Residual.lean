module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Radial
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Put the velocity and the marked response under a common
second moment before comparing with exterior prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}

open Rigid.Special.WallFilter.Score (assemble assemble_support assemble_bounded assemble_integral
  sum_price full_local)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Response.Root (Scale)
variable {μ : Grid.Law} {h : ℝ} {r : ℕ} {R : Finset Site} {F : Site → Observable}

private theorem product_moment {X Y : Observable} (hx : MemLp X 4 μ.toMeasure)
    (hy : MemLp Y 4 μ.toMeasure) :
    MemLp (X * Y) 2 μ.toMeasure ∧
      lpNorm (X * Y) 2 μ.toMeasure ≤ lpNorm X 4 μ.toMeasure * lpNorm Y 4 μ.toMeasure := by
  have : ENNReal.HolderTriple 4 4 2 := by
    constructor
    rw [← two_mul,show (4 : ENNReal) = 2*2 by norm_num,ENNReal.mul_inv (by left; norm_num)
      (by left; norm_num),← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  have hu : eLpNorm (X * Y) 2 μ.toMeasure ≤ eLpNorm X 4 μ.toMeasure * eLpNorm Y 4 μ.toMeasure :=
    eLpNorm_smul_le_mul_eLpNorm hx.aestronglyMeasurable hy.aestronglyMeasurable
  refine ⟨hx.mul hy,?_⟩
  simp only [← toReal_eLpNorm,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hx.eLpNorm_ne_top hy.eLpNorm_ne_top) hu

def residual (z : Spacing → Spacing) (n : ℕ) (h : ℝ) (x : Point 2) (i : Fin 3) (d : Fin 2)
    (R : Finset Site) (F : Site → Observable) : Observable :=
  moving z (mesh n) h x (0,i) d - assemble n (restrict R F) * signal z (mesh n) h x d

def residualPrice (W : Grid.Window) (k : ℕ) (K : ℝ) :=
  sensorPrice 2 + 729 * momentPrice W k K * sensorPrice 4

theorem residualPrice_pos (W : Grid.Window) (hk : 4 ≤ (k:ℝ)) (hK : 0 < K) :
    0 < residualPrice W k K :=
  add_pos (sensorPrice_pos _) (mul_pos (mul_pos (by norm_num)
    (momentPrice_pos W hk hK)) (sensorPrice_pos _))

theorem residual_moment (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k:ℝ)) (hK : 0 < K)
    (hs : Scale n A h) (hu : 128*h ≤ 1) (hr : 16*n ≤ r)
    (ht : Grid.Net.reach (n*h) (depth A h) + 3*n ≤ r)
    {x : Point 2} (hx : ‖x‖ ≤ 3) (i : Fin 3) (d : Fin 2) (R : Finset Site)
    {B : Stokes.Potential} (ha : ∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (B i j) y‖ ≤ K) :
    let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
    let M := depth A h
    let G := residual z n h x i d R (Stokes.full ν W H k n h M B)
    MemLp G 2 (freeCube r).toMeasure ∧ Real.sqrt (∫ σ, G σ ^ 2 ∂(freeCube r).toMeasure) ≤
      residualPrice W k K * h⁻¹^7 * M^24 := by
  intro z M G
  have hμ : Grid.Input ν (Grid.Net.reach (n*h) M + 3*n) (freeCube r) :=
    .inr ⟨r,ht,rfl⟩
  have hh := hs.spacing
  have hm : 1 ≤ M := hs.depth
  have he := momentPrice_pos W hk hK
  have hv := sensorPrice_pos 2
  obtain ⟨hy,hy',hu₁,hu₂⟩ := sensor_moment hν hs hu hr hx d i
  obtain ⟨hi,hl⟩ := assemble_moment (F := Stokes.full ν W H k n h M B) R hs.positive
    (by positivity : 0 ≤ momentPrice W k K * h⁻¹^3 * M^24)
    (fun _ ha' => full_moment hν W H hk hs hK ha ha' hμ)
  obtain ⟨hp,hp'⟩ := product_moment hi hy
  have hg : MemLp G 2 (freeCube r).toMeasure := hu₁.sub hp
  have hg' : lpNorm G 2 (freeCube r).toMeasure =
      Real.sqrt (∫ σ, G σ ^ 2 ∂(freeCube r).toMeasure) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable,Real.sqrt_eq_rpow]
    norm_num [Real.norm_eq_abs]
  rw [← hg']
  refine ⟨hg, (lpNorm_sub_le hu₁ (by norm_num)).trans ?_⟩
  have h₁ : h⁻¹^5 ≤ h⁻¹^7 :=
    pow_le_pow_right₀ (one_le_inv₀ hh |>.mpr (by linarith)) (by decide)
  have h₂ : 1 ≤ M^24 := one_le_pow₀ hm
  refine (add_le_add (show _ ≤ sensorPrice 2 * h⁻¹^7 * M^24 from
    hu₂.trans ((mul_le_mul_of_nonneg_left h₁ hv.le).trans
      (le_mul_of_one_le_right (by positivity) h₂)))
      (hp'.trans (mul_le_mul hl hy' lpNorm_nonneg (by positivity)))).trans_eq ?_
  unfold residualPrice
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
