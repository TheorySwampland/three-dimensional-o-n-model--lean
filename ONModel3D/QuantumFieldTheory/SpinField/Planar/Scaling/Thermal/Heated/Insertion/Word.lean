module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.PairRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection

/-! The covariance of a bond with a magnetic word in a row and in a compact
table, written with the bond centered in the row. The word is a finite sum
of products of single normalized spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Exterior (spin gridWord_eq)
open Exterior.Forest (pinnedSites)
open Reheat.Reconstruction (ends)
open Heat.Sign (coefficient)
open Dose (table)
open Detect (Row)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {k : ℕ}

/-- The bond z centered with its mean in μ, by translation to the origin. -/
def mark (μ : State) (z : Fin 1 → LatticeBond) (σ : SpinConfiguration 2) : ℝ :=
  centered μ (z 0).2 (moveSpin (z 0).1 σ)

theorem mark_continuous (μ : State) (z : Fin 1 → LatticeBond) : Continuous (mark μ z) :=
  (centered_continuous μ (z 0).2).comp (continuous_shift (z 0).1)

/-- The covariance in the row of the dose t, with the sign of the table. -/
def rowed (ν : State) (S : LatticeFamily) (p : RealTest) (R : ℕ) (hR : 0 < R) (t : ℝ)
    (z : Fin 1 → LatticeBond) (w : Config 2 (k+k)) : ℝ :=
  -(Unit.p ν R)⁻¹ * ∫ σ, mark (Reheat.row (Unit.T ν) t R) z σ *
    Exterior.insertion ν S p R hR w σ ∂(Reheat.row (Unit.T ν) t R).toMeasure

/-- One product of normalized spins in the expansion of the word. -/
def spins (ν : State) (S : LatticeFamily) (p : RealTest) (R : ℕ) (hR : 0 < R)
    (w : Config 2 (k+k)) (l : Fin (k+k) → Fin 2) (σ : SpinConfiguration 2) : ℝ :=
  ∏ j, spin ν S p R hR (l j) (moveSpin (pinnedSites R hR w j).1 σ)

theorem spins_continuous (R : ℕ) (hR : 0 < R) (w : Config 2 (k+k)) (l : Fin (k+k) → Fin 2) :
    Continuous (spins ν S p R hR w l) := by
  refine continuous_finsetProd _ fun j _ => ?_
  have hc : Continuous (spin ν S p R hR (l j)) := by
    unfold spin
    fun_prop
  exact hc.comp (continuous_shift _)

theorem insertion_expand (R : ℕ) (hR : 0 < R) (w : Config 2 (k+k)) (σ : SpinConfiguration 2) :
    Exterior.insertion ν S p R hR w σ =
      ∑ l : Fin (k+k) → Fin 2, coefficient (ends k) l * spins ν S p R hR w l σ := by
  rw [Exterior.insertion,gridWord_eq,Heat.Sign.expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := Exterior.spin_product ν S p R hR (Collision.cell (reciprocal R hR) ∘ w) l σ
  change _ = coefficient (ends k) l * ∏ j, spin ν S p R hR (l j)
    (moveSpin ((Collision.cell (reciprocal R hR) ∘ w) j) σ)
  rw [h]
  ring

theorem tabled_eq (hν : IsFreeBoundaryState betaChi ν) (μ : State) (M R : ℕ) (hR : 0 < R)
    (t : ℝ) (z : Fin 1 → LatticeBond) (hz : (z 0).1 ∈ box ((M+1)*R)) (w : Config 2 (k+k)) :
    let τ := (table ν (Unit.T ν) (M+1) R t).toMeasure
    tabled ν S p M R hR t z w = -(Unit.p ν R)⁻¹ *
      ((∫ σ, mark μ z σ * Exterior.insertion ν S p R hR w σ ∂τ) -
        (∫ σ, mark μ z σ ∂τ) * ∫ σ, Exterior.insertion ν S p R hR w σ ∂τ) := by
  intro τ
  let F := Exterior.insertion ν S p R hR w
  have hF : Continuous F := Exterior.continuous_insertion ν S p R hR w
  have hm := mark_continuous μ z
  have hi {G : SpinConfiguration 2 → ℝ} (hG : Continuous G) : Integrable G τ :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  let c := readings ν (bondValue 2 (0,(z 0).2)) - ∫ η, bondValue 2 (0,(z 0).2) η ∂μ.toMeasure
  have hs (σ) : Dose.Forest.thermal ν (Unit.T ν) (M+1) R (z 0) σ =
      (Unit.p ν R)⁻¹ * (c - mark μ z σ) := mark_centered hν μ hR (z 0).2 hz σ
  have h₁ : ∫ σ, Dose.Forest.thermal ν (Unit.T ν) (M+1) R (z 0) σ * F σ ∂τ =
      (Unit.p ν R)⁻¹ * (c * (∫ σ, F σ ∂τ) - ∫ σ, mark μ z σ * F σ ∂τ) := by
    simp only [hs]
    have he (σ) : (Unit.p ν R)⁻¹ * (c - mark μ z σ) * F σ =
        (Unit.p ν R)⁻¹ * (c * F σ - mark μ z σ * F σ) := by ring
    simp only [he]
    have h₃ : Integrable (fun σ => mark μ z σ * F σ) τ := hi (hm.mul hF)
    rw [integral_const_mul,integral_sub ((hi hF).const_mul c) h₃,integral_const_mul]
  have h₂ : ∫ σ, Dose.Forest.thermal ν (Unit.T ν) (M+1) R (z 0) σ ∂τ =
      (Unit.p ν R)⁻¹ * (c - ∫ σ, mark μ z σ ∂τ) := by
    simp only [hs]
    rw [integral_const_mul,integral_sub (integrable_const c) (hi hm),integral_const,probReal_univ,
      one_smul]
  change (∫ σ, _ * F σ ∂τ) - (∫ σ, _ ∂τ) * ∫ σ, F σ ∂τ = _
  rw [h₁,h₂]
  ring

/-- A row at a bounded dose lies in the band once the mesh is fine. -/
theorem eventual_row (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (L : ℝ) : ∀ᶠ R : ℕ in atTop, ∀ t ∈ Set.Icc 0 L,
      Row (temperature betaChi (Unit.T ν) R t) (Reheat.row (Unit.T ν) t R) := by
  have hT := hb.tendsto_T hν hp
  have hβ : (0:ℝ) < betaChi := Threshold.betaChi_pos
  filter_upwards [hT.eventually_ge_atTop (max 1 (2*L/betaChi))] with R hR t ht
  have hT₁ : 0 < Unit.T ν R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hle : t / Unit.T ν R ≤ betaChi/2 := by
    have h₁ := (le_max_right 1 (2*L/betaChi)).trans hR
    rw [div_le_iff₀ hβ] at h₁
    rw [div_le_iff₀ hT₁]
    linarith only [h₁,ht.2]
  have h₀ : 0 ≤ t / Unit.T ν R := div_nonneg ht.1 hT₁.le
  exact ⟨⟨by unfold temperature; linarith only [hle],by unfold temperature; linarith only [h₀]⟩,rfl⟩

theorem word_integral (τ : State) (F : (Fin (k+k) → Fin 2) → SpinConfiguration 2 → ℝ)
    (hF : ∀ l, Continuous (F l)) (c : (Fin (k+k) → Fin 2) → ℝ) :
    ∫ σ, ∑ l, c l * F l σ ∂τ.toMeasure = ∑ l, c l * ∫ σ, F l σ ∂τ.toMeasure := by
  rw [integral_finsetSum _ fun l _ => ((hF l).integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _]
  simp only [integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
