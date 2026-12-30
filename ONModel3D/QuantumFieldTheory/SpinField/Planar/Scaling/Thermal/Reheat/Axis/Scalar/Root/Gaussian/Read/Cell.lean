module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Tensor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tensor of one net of fixed fraction is read with a limit along every
realization, in the density of the unit mesh. The lattice width of the net
is the number of steps in a unit length times the fraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress (position direction)
open Stress.Fixed
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Read
open scoped Topology

variable (d : Design) {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {t : Spacing} {M : ℝ}

/-- The design average of the centered roots without the volume factor. -/
def average (M : ℝ) (p : Part) (b : Length.Band) (ℓ : ℝ) : SpinConfiguration 2 → ℝ :=
  fun σ => ∫ ω, centeredRoot (Grid.Window.standard d.k d.hk) (Grid.heights d.k d.height) d.k
    (XY.freeState b) M p ℓ ω σ ∂(Grid.Net.law (Grid.heights d.k d.height)).toMeasure

theorem scalar_average (b : Length.Band) (n : ℕ) (h : ℝ) (p : Part) :
    d.scalar b n h p = fun σ => ((d.k:ℝ)^3 * (n*h)⁻¹^3) *
      d.average (Mesh.depth d.A h) p b (n*h) σ := rfl

theorem average_continuous (hM : 1 ≤ M) (p : Part) (b : Length.Band) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (d.average M p b ℓ) := by
  have hk : 1 ≤ (d.k:ℝ) := by linarith [d.hk]
  have hK : 0 < (d.k:ℝ)^3 := by positivity
  obtain ⟨B,hB,hv⟩ := valid (Grid.Window.standard d.k d.hk) (XY.freeState b)
    (Grid.heights d.k d.height) ℓ hk hM
  have h := (plan_entry hv one_pos hB hM hK hℓ (roots (Grid.Window.standard d.k d.hk)
    (XY.freeState b) (Grid.heights d.k d.height) ℓ hk hM) p).1
  refine (h.const_mul ((d.k:ℝ)^3 * ℓ⁻¹^3)⁻¹).congr fun σ => ?_
  change ((d.k:ℝ)^3 * ℓ⁻¹^3)⁻¹ * (((d.k:ℝ)^3 * ℓ⁻¹^3) * d.average M p b ℓ σ) = _
  exact inv_mul_cancel_left₀ (by positivity) _

theorem average_settles (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hM : 1 ≤ M) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hsize : 204 * t.val * M ≤ ρ)
    (Q : FieldLaw 2) (p : Part) : Settles S Q t ρ (d.average M p) := by
  intro n l y hy
  obtain ⟨V,hV⟩ := average_value (Grid.Window.standard d.k d.hk) (Grid.heights d.k d.height) d.k
    t hS hg hη hc hC d.hk hM hρ hρ' hsize Q p l hy
  exact ⟨V,widen hS hg hη hc (fun b z ℓ w => entry b z (d.average M p b ℓ) l w) hV⟩

private theorem internal_continuous (hM : 1 ≤ M) (p : Part) (b : Length.Band) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : Continuous (internalAverage (d.average M p b ℓ)) :=
  continuous_internal (d.average_continuous hM p b hℓ)

private theorem lift_settles (hM : 1 ≤ M) (p : Part) (h : Settles S Q t ρ (d.average M p))
    (i j : Fin 3) : Settles S Q t ρ (fun b ℓ σ => Grid.lift p (d.average M p b ℓ) σ i j) ∧
      ∀ b ℓ, 0 < ℓ → Continuous fun σ => Grid.lift p (d.average M p b ℓ) σ i j := by
  let X := fun b ℓ => internalAverage (d.average M p b ℓ)
  let A (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :=
    (cubeMatrix π s * polarization p * (cubeMatrix π s).transpose) i j
  let F (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (b : Length.Band) (ℓ : ℝ)
    (σ : SpinConfiguration 2) := A π s * X b ℓ (σ ∘ signedPermutation π (direction ∘ s))
  have hXc (b ℓ) (hℓ : 0 < ℓ) : Continuous (X b ℓ) := d.internal_continuous hM p b hℓ
  have hX : Settles S Q t ρ X := h.internal fun b ℓ hℓ => d.average_continuous hM p b hℓ
  have hF (π s) : Settles S Q t ρ (F π s) := (hX.turn hXc π s).smul (A π s)
  have hFc (π s b ℓ) (hℓ : 0 < ℓ) : Continuous (F π s b ℓ) :=
    continuous_const.mul ((hXc b ℓ hℓ).comp (continuous_pi fun x => continuous_apply _))
  have he (b ℓ) : (fun σ => Grid.lift p (d.average M p b ℓ) σ i j) =
      fun σ => projectCoefficient p * ∑ π, ∑ s, F π s b ℓ σ := by
    funext σ
    simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,F,X,A,
      mul_comm (internalAverage _ _)]
  rw [show (fun b ℓ σ => Grid.lift p (d.average M p b ℓ) σ i j) =
    fun b ℓ σ => projectCoefficient p * ∑ π, ∑ s, F π s b ℓ σ from funext fun b => funext (he b)]
  constructor
  · exact (Settles.sum _ (fun π _ => Settles.sum _ (fun s _ => hF π s) fun s _ => hFc π s)
      fun π _ b ℓ hℓ => continuous_finsetSum _ fun s _ => hFc π s b ℓ hℓ).smul _
  · intro b ℓ hℓ
    rw [he]
    exact continuous_const.mul (continuous_finsetSum _ fun π _ =>
      continuous_finsetSum _ fun s _ => hFc π s b ℓ hℓ)

private theorem lift_smul (p : Part) (a : ℝ) (X : SpinConfiguration 2 → ℝ)
    (σ : SpinConfiguration 2) (i j : Fin 3) :
    Grid.lift p (fun σ => a * X σ) σ i j = a * Grid.lift p X σ i j := by
  have h (σ : SpinConfiguration 2) : internalAverage (fun σ => a * X σ) σ =
      a * internalAverage X σ := integral_const_mul _ _
  simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,h,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The tensor of the design averages. -/
def averageTensor (M : ℝ) (i j : Fin 3) (b : Length.Band) (ℓ : ℝ) : SpinConfiguration 2 → ℝ :=
  fun σ => Grid.tensor (fun p => d.average M p b ℓ) σ i j

theorem cell_average (b : Length.Band) (n : ℕ) (h : ℝ) (i j : Fin 3) (σ : SpinConfiguration 2) :
    d.cell b n h i j σ = ((d.k:ℝ)^3 * (n*h)⁻¹^3) *
      d.averageTensor (Mesh.depth d.A h) i j b (n*h) σ := by
  rw [cell,averageTensor,Grid.tensor,Grid.tensor,Matrix.add_apply,Matrix.add_apply,mul_add]
  exact congrArg₂ (· + ·) (lift_smul _ _ _ σ i j) (lift_smul _ _ _ σ i j)

/-- The reading of the net of fraction h at the density of the unit mesh. -/
theorem level_limit (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hsize : 204 * t.val * Mesh.depth d.A h ≤ ρ) (Q : FieldLaw 2) (i j : Fin 3) {n : ℕ}
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Apart (2*ρ) y) :
    ∃ V : ℝ, ∀ (r : Row S Q y) (m : ℕ → ℕ),
      Tendsto (fun k => (r.a k).val * (m k * h)) atTop (𝓝 t.val) →
      Tendsto (fun k => ((r.a k).val^3)⁻¹ * entry (r.b k) (r.z k) (d.cell (r.b k) (m k) h i j)
        l (r.w k)) atTop (𝓝 V) := by
  have hM := Mesh.depth_one d.hA hh hh'
  have hs (p : Part) := d.average_settles hS hg hη hc hC hM hρ hρ' hsize Q p
  have hd := d.lift_settles hM .diagonal (hs .diagonal) i j
  have he := d.lift_settles hM .shear (hs .shear) i j
  obtain ⟨V,hV⟩ := hd.1.add he.1 hd.2 he.2 n l y hy
  refine ⟨(d.k:ℝ)^3 * t.val⁻¹^3 * V,fun r m hm => ?_⟩
  let r' : WideRow S Q y t := { r with ℓ := fun k => m k * h, size := hm }
  have ht : t.val ≠ 0 := t.property.ne'
  refine ((((hm.inv₀ ht).pow 3).const_mul ((d.k:ℝ)^3)).mul (hV r')).congr fun k => ?_
  have hc : d.cell (r.b k) (m k) h i j = fun σ => ((d.k:ℝ)^3 * (m k*h)⁻¹^3) *
      d.averageTensor (Mesh.depth d.A h) i j (r.b k) (m k*h) σ :=
    funext fun σ => d.cell_average _ _ _ i j σ
  rw [hc,entry_smul,mul_inv]
  change (d.k:ℝ)^3 * ((r.a k).val⁻¹ * (m k * h)⁻¹)^3 *
    entry (r.b k) (r.z k) (d.averageTensor (Mesh.depth d.A h) i j (r.b k) (m k*h)) l (r.w k) = _
  rw [mul_pow,inv_pow (r.a k).val]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
