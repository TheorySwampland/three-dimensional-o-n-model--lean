module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Between two heat factors a magnetic table defines an operator linear in
the table. Every price at an intermediate wall controls its norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit Measured normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

namespace Grid

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

variable {π : ℕ → Location → Site} {Z Y : Table} {ρ a b M : ℝ}

def row (π : ℕ → Location → Site) (Z : Table) (a b : ℝ) (i : ℕ) : Whole ν →L[ℂ] Whole ν :=
  sandwich hν (g.bounded π Z i) (2*count t a i) (2*count t b i)

/-- The physical insertion of the table sampled at the specified sites. -/
def op (π : ℕ → Location → Site) (Z : Table) (a b : ℝ) : H →L[ℂ] H :=
  physicalLimit hν hW g.tends (g.row π Z a b)

theorem point_row (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ)) (a b : ℝ) :
    ∀ᶠ i in U, (g.point hπ hρ hZ).row hν a b i = g.row π Z a b i := by
  filter_upwards [g.point_read hπ hρ hZ] with i hi
  rw [Point.row,row]
  exact sandwich_congr hν _ _ _ _ hi

theorem tame (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ))
    (ha : 16*ρ < a) (hb : 16*ρ < b) : Tame U (g.row π Z a b) :=
  ((g.point hπ hρ hZ).tame hν Current.bounded_twist g.tends hρ ha hb).congr
    (g.point_row hπ hρ hZ a b)

theorem point_op (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ))
    (ha : 16*ρ < a) (hb : 16*ρ < b) :
    (g.point hπ hρ hZ).op hν hW g.tends a b = g.op hW π Z a b :=
  limit_eventually hν hW g.tends
    ((g.point hπ hρ hZ).tame hν Current.bounded_twist g.tends hρ ha hb) (g.point_row hπ hρ hZ a b)

/-- The same price constant works for all tables and times. -/
theorem op_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ {π Z ρ a b M}, g.Follows π → 0 < ρ → Z ∈ Clean (ball 0 ρ) →
      16*ρ < a → 16*ρ < b → Table.Priced hν g.F g.p g.Q Z ρ M → ‖g.op hW π Z a b‖ ≤ C*M := by
  obtain ⟨C,hC,h⟩ := sandwich_bound hν Current.bounded_twist
  refine ⟨C,hC,fun {π Z ρ a b M} hπ hρ hZ ha hb hM => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := hM.nonneg g.cluster hρ.le
  refine limit_norm hν hW g.tends (by positivity) ?_
  filter_upwards [g.inside hπ hρ.le hZ,wall_large g.tends hρ 1,
    wall_below g.tends hρ.le ha,wall_below g.tends hρ.le hb,
    g.price hπ hρ.le hM (div_pos hε hC)] with i hi h₁ h₂ h₃ h₄
  exact (h _ _ _ h₁ h₂ h₃ _ (g.bounded π Z i) hi).trans
    ((mul_le_mul_of_nonneg_left h₄ hC.le).trans_eq (by rw [mul_add,mul_div_cancel₀ _ hC.ne']))

theorem op_add (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ))
    (hY : Y ∈ Clean (ball 0 ρ)) (ha : 16*ρ < a) (hb : 16*ρ < b) :
    g.op hW π (Z + Y) a b = g.op hW π Z a b + g.op hW π Y a b := by
  rw [op,op,op,← limit_add hν hW g.tends (g.tame hπ hρ hZ ha hb) (g.tame hπ hρ hY ha hb)]
  congr 1
  funext i
  rw [row,row,row,← sandwich_add]
  refine sandwich_congr hν _ _ _ _ ?_
  exact sample_add _ _

theorem op_sub (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ))
    (hY : Y ∈ Clean (ball 0 ρ)) (ha : 16*ρ < a) (hb : 16*ρ < b) :
    g.op hW π (Z - Y) a b = g.op hW π Z a b - g.op hW π Y a b := by
  rw [op,op,op,← limit_sub hν hW g.tends (g.tame hπ hρ hZ ha hb) (g.tame hπ hρ hY ha hb)]
  congr 1
  funext i
  rw [row,row,row,← sandwich_sub]
  refine sandwich_congr hν _ _ _ _ ?_
  exact funext fun _ => map_sub (MvPolynomial.eval _) Z Y

theorem op_smul (hπ : g.Follows π) (hρ : 0 ≤ ρ) (hZ : Z ∈ Clean (ball 0 ρ))
    (ha : 16*ρ < a) (hb : 16*ρ < b) (z : ℝ) :
    g.op hW π (z • Z) a b = (z:ℂ) • g.op hW π Z a b := by
  rw [op,op,← limit_smul hν hW g.tends (g.tame hπ hρ hZ ha hb)]
  congr 1
  funext i
  rw [row,row,← sandwich_smul]
  exact sandwich_congr hν _ _ _ _ (sample_smul _ _)

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
