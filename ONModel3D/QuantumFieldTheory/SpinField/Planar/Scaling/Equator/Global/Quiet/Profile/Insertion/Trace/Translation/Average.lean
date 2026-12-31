module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Pairing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Move the average of the actual stress from the lattice
observable to the test. No estimate for a derivative of the
microscopic stress or for a shifted spin is needed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical NonGaussian Stress.Fixed MeasureTheory
open Selection.Observation.Estimate
open Discrete.Cover (Layout box_le)
open Discrete (Raw diff moment)
open Equator.Trace
open Ward (curl correlation)
open Ward.Stream (word soft extend reading)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift)

variable {n m H r M k ℓ : ℕ} {b : Spacing} {x : Fin n → Site} {z y : Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw} {B : ℝ}

theorem strain_shift (b : Spacing) (F : Difference.Tensor) (z y : Site) (i j : Fin 3) :
    diff b i (curl (moved z F) j) (y+z) = diff b i (curl F j) y := by
  have hs (d : Site) : curl (moved z F) j (d+z) = curl F j d := by
    simp only [curl,Difference.delta,moved,
      show ∀ a : Site, d+z+a-z = d+a from fun a => by abel,
      show ∀ a : Site, d+z-a-z = d-a from fun a => by abel]
  rw [diff,diff,show y+z+Construction.Displacement.step i = y+Construction.Displacement.step i+z
    by abel,show y+z-Construction.Displacement.step i = y-Construction.Displacement.step i+z
    by abel,hs,hs]

def fits (M : ℕ) (F : Difference.Tensor) : Prop :=
  ∀ i j y, y ∉ box (3*M/4) → F i j y = 0

theorem fits.inactive {F : Difference.Tensor} (h : fits M F) (hM : 12 ≤ M)
    (b : Spacing) (i j : Fin 3) (hy : y ∉ box M) : diff b i (curl F j) y = 0 := by
  have hh (v : Site) (hv : v ∉ box (M-2)) : curl F j v = 0 :=
    Ward.Blur.curl_zero F (by omega : 3 ≤ M) (fun i j z hz => h i j z
      (fun ha => hz (box_le (by omega : 3*M/4 ≤ M-3) ha))) hv j
  exact Rigid.Special.WallFilter.Lattice.diff_support b i hh (by omega : M-2+1 ≤ M) y hy

theorem shifted_sum {F : Difference.Tensor} (h : fits M F) (h' : fits M (moved z F))
    (hM : 12 ≤ M) (b : Spacing) (i j : Fin 3) (f : Site → ℝ) :
    (∑ y ∈ box M, diff b i (curl F j) y * f (y+z)) =
      ∑ y ∈ box M, diff b i (curl (moved z F) j) y * f y := by
  have hs := (Equiv.addRight z).tsum_eq
    (fun y => diff b i (curl (moved z F) j) y * f y)
  simp only [Equiv.coe_addRight,strain_shift] at hs
  rw [tsum_eq_sum (s := box M) (fun _ hy => by rw [h.inactive hM b i j hy,zero_mul]),
    tsum_eq_sum (s := box M) (fun _ hy => by rw [h'.inactive hM b i j hy,zero_mul])] at hs
  exact hs

theorem correlation_average (hν : IsFreeBoundaryState betaChi ν)
    (hu : Construction.Mesh.Local ν U k B) (l : Fin n → Fin 2) (x : Fin n → Site)
    (ℓ : ℕ) (i j : Fin 3) (y : Site) :
    correlation ν (Discrete.Change.smooth ℓ U) l x i j y =
      ((box ℓ).card:ℝ)⁻¹ * ∑ z ∈ box ℓ, correlation ν U l x i j (y+z) := by
  let X : Observable := fun σ => U σ i j
  have he : (fun σ => Discrete.Change.smooth ℓ U σ i j) =
      ((box ℓ).card:ℝ)⁻¹ • ∑ z ∈ box ℓ, shift z X := by
    funext σ
    rw [Discrete.Change.smooth_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    rfl
  have hi := (hu.state i j).1.integrable (by norm_num)
  rw [correlation,he,Discrete.moment_smul]
  simp only [Discrete.moment,correlation,X,QFTInfra.LatticeMaximalCorrelation.shift_sum,Finset.sum_apply,
    Finset.sum_mul,shift_shift]
  rw [integral_finsetSum _ (fun z _ => Discrete.moment_integrable l x hν hi (y+z))]

theorem reading_sum (hν : IsFreeBoundaryState betaChi ν) (hu : Construction.Mesh.Local ν U k B)
    (hs : ∀ ω, (U ω).IsSymm) (l : Fin n → Fin 2) (x : Fin n → Site) (b : Spacing)
    (F : Difference.Tensor) (M : ℕ) :
    reading ν b U l x M (extend b M F) =
      ∑ j, ∑ i, ∑ y ∈ box M, diff b i (curl F j) y * correlation ν U l x i j y := by
  rw [Ward.Stream.reading]
  refine (Finset.sum_congr rfl (fun _ hy => Ward.Stream.moment_strain hν hu hs b l x F hy)).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem average_reading (hν : IsFreeBoundaryState betaChi ν) (hu : Construction.Mesh.Local ν U k B)
    (hs : ∀ ω, (U ω).IsSymm) {B' : ℝ} {k' : ℕ}
    (hv : Construction.Mesh.Local ν (Discrete.Change.smooth ℓ U) k' B')
    (l : Fin n → Fin 2) (p : Layout m H M x) (hh : 32*m ≤ H)
    (hr : 3*r ≤ m) (hℓ : ℓ ≤ m) (b : Spacing) :
    let F := soft r (word b H x)
    reading ν b (Discrete.Change.smooth ℓ U) l x M (extend b M F) =
      ((box ℓ).card:ℝ)⁻¹ * ∑ z ∈ box ℓ, reading ν b U l x M (extend b M (moved z F)) := by
  intro F
  have hM : 12 ≤ M := by have := p.wide; have := p.outer; omega
  have hf (z : Site) (hz : z ∈ box m) : fits M (moved z F) :=
    fun i j _ hy => padded_shift p hh hr hz b i j hy
  have h : fits M F := by
    simpa only [show moved 0 F = F from by funext i j y; simp [moved]] using
      hf 0 (Construction.Displacement.origin_mem _)
  rw [reading_sum hν hv (Discrete.Change.smooth_symmetric hs ℓ)]
  simp only [reading_sum hν hu hs,correlation_average hν hu,Finset.mul_sum]
  rw [Finset.sum_comm (s := box ℓ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := box ℓ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := box M)]
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [mul_left_comm _ ((box ℓ).card:ℝ)⁻¹,← Finset.mul_sum]
  rw [shifted_sum h (hf z (box_le hℓ hz)) hM]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
end
