module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local comparison with the free cube, and the wall templates
and coefficients for the low levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Selection.Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low)
open Eliminate.Wall (Test Outer row channel column column_apply)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical Ring RealInnerProductSpace Topology

local notation "Ω" => SpinConfiguration 2

/-- A local reading in infinite volume is dominated by the free cube. -/
theorem volume_bound {H : ℝ} (hH : 0 < H) (hp : Pin H) {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (hr : 1 ≤ r) {X : Ω → ℝ}
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    ∫ σ, |X σ| ∂ν.toMeasure ≤ H*∫ σ, |X σ| ∂(freeCube r).toMeasure := by
  let Y : Ω → ℝ := fun σ => |X σ|
  have hY : IsBoundedObservable Y := by
    obtain ⟨B,hB⟩ := hX.2
    exact ⟨hX.1.abs,B,fun σ => by rw [abs_abs]; exact hB σ⟩
  have hG : IsBoundedObservable (fromWall r Y) := hY.gibbsAverage _
  have h₀ (σ : Ω) : 0 ≤ fromWall r Y σ := integral_nonneg fun τ => abs_nonneg _
  have h₁ : ∫ σ, Y σ ∂ν.toMeasure = ∫ σ, fromWall r Y σ ∂ν.toMeasure :=
    StatisticalMechanics.integral_update_of_gibbs (StatisticalMechanics.free_isGibbs hν) (box (r-1)) (hY.integrable ν)
  have h₂ : ∫ σ, Y σ ∂(freeCube r).toMeasure = ∫ σ, fromWall r Y σ ∂(freeCube r).toMeasure :=
    (free_average hr le_rfl hY).symm
  have hd : DependsOn (fromWall r Y) (cubeWall r : Set Site) :=
    wall_dependsOn hr hY.1 fun σ τ e => congrArg abs (hs e)
  have hz : Apart (fun _ : Fin 1 => (0:Site)) r := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have h := WallGate.wall_bound hν hH hr (hp r hr) hz (fun _ => fromWall r Y) (fun _ => hG)
    fun _ => hd
  simp only [boxWord,Fintype.prod_unique,pow_one] at h
  have hshift (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate (0:Site) σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simp only [hshift,abs_of_nonneg (h₀ _)] at h
  change ∫ σ, Y σ ∂ν.toMeasure ≤ H*∫ σ, Y σ ∂(freeCube r).toMeasure
  rw [h₁,h₂]
  exact h

variable {Γ : Type} [Group Γ] [Fintype Γ] {T : Γ → Ω → Ω} {ν : ProbabilityMeasure Ω}
    {Q : FieldLaw 2} {Δ q : ℝ} [FiniteDimensional ℝ (low Q Δ q)] {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (low Q Δ q)) {i : ℕ}

/-- The symmetric centered template of one low vector. -/
def template (T : Γ → Ω → Ω) (ν : ProbabilityMeasure Ω) (F : κ → Test i) (x : low Q Δ q) : Ω → ℝ :=
  center ν (mean T (fromWall (2*i) (column e F x).val))

/-- The coefficient of the low vector in a reading. -/
def coefficient (ν : ProbabilityMeasure Ω) (F : κ → Test i) (G : κ → Outer) (X : Ω → ℝ) :
    low Q Δ q :=
  if h : IsBoundedObservable X ∧ DependsOn X (box i : Set Site) then
    (channel e ν F G)⁻¹ʳ (row e ν i G ⟨X,h⟩) else 0

omit [FiniteDimensional ℝ (low Q Δ q)] in
theorem column_bound {F : κ → Test i} {B : ℝ} (hF : ∀ j σ, |(F j).val σ| ≤ B) (x : low Q Δ q)
    (σ : Ω) : |(column e F x).val σ| ≤ Fintype.card κ*B*‖x‖ := by
  rw [column_apply,Submodule.coe_sum,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B*‖x‖) fun j _ => ?_).trans_eq ?_)
  · rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,abs_mul,mul_comm]
    have h := abs_real_inner_le_norm (e j) x
    rw [e.orthonormal.1,one_mul] at h
    exact mul_le_mul (hF j σ) h (abs_nonneg _) ((abs_nonneg _).trans (hF j σ))
  · rw [card_univ,nsmul_eq_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
