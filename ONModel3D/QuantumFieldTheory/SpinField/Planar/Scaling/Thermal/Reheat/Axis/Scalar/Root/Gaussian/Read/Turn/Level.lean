module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Observation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The limiting tensor of the Gaussian nets has the full orthogonal symmetry.
Every level is a mean over all frames, so the symmetry holds before the nets
become fine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress (position)
open Read (Apart Row WideRow)
open Read.Turn (Scene strain designMean tensor_limit designMean_turn)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {Q : FieldLaw 2}
    {U q γ ρ η c C r : ℝ} {n : ℕ}

/-- The physical size of the level j for the zoom r. -/
def size (r : ℝ) (hr : 0 < r) (j : ℕ) : Spacing :=
  ⟨r⁻¹ * fraction j,mul_pos (inv_pos.mpr hr) (fraction_pos j)⟩

theorem scene (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) {j : ℕ}
    (hsize : 204 * (r⁻¹ * fraction j) * d.trim j ≤ ρ) :
    Scene S Q d.k (d.trim j) (size r hr j) ρ :=
  ⟨hS,⟨η,c,C,hη,hc,hC,hg⟩,hQ,d.hk,Mesh.depth_one d.hA (fraction_pos j) (fraction_le j),hρ,hρ',hsize⟩

/-- The value of a level as a mean over the public design. -/
theorem level_mean (hr : 0 < r) {j : ℕ} (h : Scene S Q d.k (d.trim j) (size r hr j) ρ)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Apart (2*ρ) y) (i t : Fin 3) :
    d.Level S Q r hr j l y i t ((d.k:ℝ)^3 * (size r hr j).val⁻¹^3 *
      designMean d S Q (d.trim j) (size r hr j) (strain i t) l y) := by
  intro b a z w hreal hw
  have hm : Tendsto (fun k => (zoomMesh r hr (a k)).val * (level (a k) j * fraction j)) atTop
      (𝓝 (size r hr j).val) := by
    refine ((span_physical (mesh_vanishing hr hreal.fine) j).const_mul r⁻¹).congr fun k => ?_
    change r⁻¹ * ((a k).val * (level (a k) j * fraction j)) =
      r⁻¹ * (a k).val * (level (a k) j * fraction j)
    ring
  let r' : WideRow S Q y (size r hr j) :=
    ⟨⟨b,zoomMesh r hr ∘ a,z,w,hreal,hw⟩,fun k => level (a k) j * fraction j,hm⟩
  have ht : (size r hr j).val ≠ 0 := (size r hr j).property.ne'
  refine ((((hm.inv₀ ht).pow 3).const_mul ((d.k:ℝ)^3)).mul
    (tensor_limit d h i t l hy r')).congr fun k => ?_
  have hc : d.cell (b k) (level (a k) j) (fraction j) i t = fun σ =>
      ((d.k:ℝ)^3 * (level (a k) j * fraction j)⁻¹^3) *
        d.averageTensor (d.trim j) i t (b k) (level (a k) j * fraction j) σ :=
    funext fun σ => d.cell_average _ _ _ i t σ
  rw [entry_zoom,hc,Read.entry_smul,mul_inv,mul_pow,inv_pow (zoomMesh r hr (a k)).val]
  change _ * entry (b k) (z k) (d.averageTensor (d.trim j) i t (b k) (level (a k) j * fraction j))
    l (w k) = _
  ring

theorem levelValue_mean {j : ℕ} (h : Scene S Q d.k (d.trim j) (size 1 one_pos j) ρ)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Apart (2*ρ) y) (i t : Fin 3) :
    d.levelValue S Q j l y i t = (d.k:ℝ)^3 * (size 1 one_pos j).val⁻¹^3 *
      designMean d S Q (d.trim j) (size 1 one_pos j) (strain i t) l y :=
  (d.levelValue_spec ⟨_,d.level_mean one_pos h l hy i t⟩).unique d
    (d.level_mean one_pos h l hy i t) h.member

theorem levelValue_turn {j : ℕ} (h : Scene S Q d.k (d.trim j) (size 1 one_pos j) ρ)
    {O : Stress.Tensor} (hO : Oᵀ * O = 1) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Apart (2*ρ) y) (hy' : Apart (2*ρ) (fun i => O *ᵥ y i)) (i t : Fin 3) :
    d.levelValue S Q j l (fun i => O *ᵥ y i) i t =
      ∑ a, ∑ b, O i a * O t b * d.levelValue S Q j l y a b := by
  simp only [d.levelValue_mean h l hy,d.levelValue_mean h l hy',designMean_turn d h hO i t l hy hy',
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Separate nonzero points are separated by a positive distance. -/
theorem exists_apart {z : Config 2 n} (h₀ : ∀ i, z i ≠ 0) (hi : Function.Injective z) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Apart (2*ρ) z := by
  have h {c : ℝ} (hc : 0 < c) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 4*(2*ρ) ≤ c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < c/8 by positivity)] with ρ hρ
    linarith [hρ.2]
  have h₁ : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i, 4*(2*ρ) ≤ ‖z i‖ :=
    eventually_all.mpr fun i => h (norm_pos_iff.mpr (h₀ i))
  have h₂ : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → 4*(2*ρ) ≤ ‖z i - z j‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun ρ hne => (hne hij).elim
    · filter_upwards [h (norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hij)))] with ρ hρ _
      exact hρ
  filter_upwards [h₁,h₂] with ρ h₁ h₂
  exact ⟨h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
