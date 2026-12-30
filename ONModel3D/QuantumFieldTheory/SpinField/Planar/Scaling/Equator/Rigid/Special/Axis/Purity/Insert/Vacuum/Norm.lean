module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Projection to the physical Hilbert space does not increase the norm
of the reflected pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap.Traction (mirror)
open Planar.Stress (position)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Matrix
open Equator.Loop.Time.Light.Ultra
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "Ω" => origin hν (nested_le U hW) g.tends

theorem norm_square {Z : Table} {a ρ : ℝ} (hZ : Z ∈ Clean (ball 0 ρ))
    (hρ : 0 < ρ) (ha : 16*ρ < a) :
    ‖g.op hW g.cell Z a a Ω‖ ^ 2 ≤ pairing g.Q a Z := by
  let z := g.op hW g.cell Z a a Ω
  obtain ⟨ξ,hξ⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
    (tendsto_nat_floor_atTop.comp g.tends) (toWhole hν hW g.tends z)
  have hn := norm_vector U ξ
  rw [hξ,LinearIsometry.norm_map] at hn
  have h := limit_inner hν hW g.tends (g.tame g.follows_cell hρ.le hZ ha ha)
    hξ (toWhole_origin hν hW g.tends).symm
  have hp := row_limit g hZ hρ ha
  have h₁ : ‖⟪z,z⟫_ℂ‖^2 ≤ ‖z‖^2 * pairing g.Q a Z := by
    refine le_of_tendsto_of_tendsto (h.norm.pow 2) ((hn.pow 2).mul hp) (.of_forall fun i => ?_)
    dsimp only
    rw [← mul_pow]
    have hi := norm_inner_le_norm (𝕜 := ℂ) (ξ.val i)
      (g.row g.cell Z a a i ((Plane.vacuum ν).val i))
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq (‖z‖^2)] at h₁
  rcases (sq_nonneg ‖z‖).eq_or_lt with he|he
  · change ‖z‖^2 ≤ _
    rw [← he]
    exact ge_of_tendsto hp (.of_forall fun _ => sq_nonneg _)
  exact le_of_mul_le_mul_left h₁ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
