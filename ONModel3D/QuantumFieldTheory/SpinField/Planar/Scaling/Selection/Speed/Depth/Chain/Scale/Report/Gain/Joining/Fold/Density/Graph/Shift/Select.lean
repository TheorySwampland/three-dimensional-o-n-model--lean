module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Weight

/-! Read one measurable coordinate of a full signed array. The bound is independent of the chosen period and of the number of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


open Resolve (Both branch branch_bound)
variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace P]
    {e : P → ℤ} {ρ : ℝ}

theorem measurable_reading (he : Measurable e) (T : ℤ → Table.Map P) :
    Measurable (fun p => T (e p) p) := by
  have h : Measurable (fun b : ℤ × P => T b.1 b.2) :=
    measurable_from_prod_countable_right fun j => Table.measurable (T j)
  exact h.comp (he.prodMk (measurable_id (α := P)))

theorem reading_norm (e : P → ℤ) (L : V →L[ℝ] Table.Map P) (z : Both V) (p : P) :
    ‖L (branch (e p) z) p‖ ≤ ‖L‖ * ‖z‖ :=
  (Table.norm_eval_le _ _).trans (((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (branch_bound z _) (norm_nonneg _))))

def select (he : Measurable e) (L : V →L[ℝ] Table.Map P) : Both V →L[ℝ] Table.Map P :=
  LinearMap.mkContinuous
    { toFun := fun z => Table.ofBound (fun p => L (branch (e p) z) p)
        (measurable_reading he (fun j => L (branch j z))) (‖L‖ * ‖z‖) (reading_norm e L z)
      map_add' := fun a b => by
        refine Table.ext fun p => ?_
        change L (branch (e p) (a+b)) p = L (branch (e p) a) p + L (branch (e p) b) p
        rw [map_add,map_add]
        rfl
      map_smul' := fun c a => by
        refine Table.ext fun p => ?_
        change L (branch (e p) (c • a)) p = c * L (branch (e p) a) p
        rw [map_smul,map_smul]
        rfl } ‖L‖ fun z =>
    (Table.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg z))).mpr (reading_norm e L z)

theorem select_apply (he : Measurable e) (L : V →L[ℝ] Table.Map P) (z : Both V) (p : P) :
    select he L z p = L (branch (e p) z) p := rfl

theorem select_norm (he : Measurable e) (L : V →L[ℝ] Table.Map P) :
    ‖select he L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

def weigh (he : Measurable e) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) : Table.Map P →L[ℝ] Table.Map P :=
  Flow.pullback id measurable_id (fun p => ρ^(e p).natAbs)
    ((measurable_of_countable (f := fun j : ℤ => ρ^j.natAbs)).comp he) zero_le_one fun p => by
      rw [abs_of_nonneg (pow_nonneg hρ.1.le _)]
      exact pow_le_one₀ hρ.1.le hρ.2.le

theorem weigh_apply (he : Measurable e) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (y : Table.Map P) (p : P) :
    weigh he hρ y p = ρ^(e p).natAbs * y p := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift
end
