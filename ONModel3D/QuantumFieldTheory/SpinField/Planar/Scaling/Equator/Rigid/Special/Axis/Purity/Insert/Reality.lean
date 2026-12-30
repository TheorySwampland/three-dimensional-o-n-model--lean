module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Causal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! A reflected choice of sites implements adjunction on the lattice. In
the limit the contribution of energy above three vanishes, leaving exactly
the sign needed for Hermiticity of the Wick rotated column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (axialUnit normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Network.Eliminate.Origin.Cap.Traction (Templates SpinTwo scaled scaled_ball seed_compare)
open Selection.Letter.Packet.Field.Radial (System)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Critical.Interaction (Scales)
open Selection.Network.Mobius (Inner)
open Selection.Network.Eliminate.Origin.Cap.Traction (mirror)
open Thermal.Infrared.Energy (cut cut_frame)
open Planar.Stress.Insertion.Radial (spatial spatial_state)
open scoped Matrix
open Planar.Stress (position)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

namespace Grid

def reverseCell (g : Grid hν U t) (i : ℕ) (x : Location) : Site :=
  axisReflection 0 0 (g.cell i (mirror *ᵥ x))

theorem follows_reverse (g : Grid hν U t) : g.Follows g.reverseCell := by
  intro x _
  have hc : Continuous (mirror.mulVec : Location → Location) :=
    Matrix.mulVecLin mirror |>.continuous_of_finiteDimensional
  have h := (hc.tendsto _).comp (g.follows_cell (mirror *ᵥ x) (Set.mem_univ _))
  rw [mirror_twice] at h
  refine h.congr fun i => ?_
  funext j
  change (mirror *ᵥ position (g.a i) (g.cell i (mirror *ᵥ x))) j = _
  rw [mirror,Matrix.mulVec_diagonal]
  fin_cases j <;> simp [position,reverseCell,axisReflection,mirror]

theorem read_reverse (g : Grid hν U t) (Z : Table) (i : ℕ) :
    Insert.flip (g.read g.reverseCell Z i) = g.read g.cell (reflected Z) i := by
  rw [read,read,reflected,sample_push]
  have he : axisReflection 0 0 ∘ g.reverseCell i = g.cell i ∘ mirror.mulVec := by
    funext x
    simp [reverseCell,axisReflection]
  rw [← he]
  rfl

theorem op_reverse {Z : Table} {a b L : ℝ} (hL : 0 < L) (hZ : Z ∈ Clean (ball 0 L))
    (ha : 16*L < a) (hb : 16*L < b) :
    (g.op hW g.reverseCell Z a b).adjoint = g.op hW g.cell (reflected Z) b a := by
  rw [op,op,← limit_adjoint hν hW g.tends (g.tame g.follows_reverse hL.le hZ ha hb)]
  congr 1
  funext i
  rw [row,row,sandwich_adjoint]
  exact sandwich_congr hν _ _ _ _ (g.read_reverse Z i)

end Grid

namespace Column

private theorem reverse_error (k : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ e : ℝ in 𝓝[>] 0,
      (g.op hW g.reverseCell (X.entry k e) a b).adjoint -
        (wickSign k : ℂ) • X.approx hW k b a e =
        g.op hW g.cell (scaled X.Δ e (reflected (X.table k 0) - wickSign k • X.table k 0)) b a := by
  let L := min a b / 32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha,min_le_left a b]
  have h₂ : 16*L < b := by unfold L; linarith only [hb,min_le_right a b]
  filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with e he
  have hZ := X.clean k he.1 (show 2*e < L by linarith only [he.2])
  have hu : unit ≤ 1 := by unfold unit; norm_num
  have hd : e*unit ≤ L := (mul_le_of_le_one_right he.1.le hu).trans (by linarith only [he.2,hL])
  have hY : reflected (X.entry k e) ∈ Clean (ball 0 L) := by
    rw [entry,reflected_scaled]
    exact clean_mono (Traction.inner_unit_ball hd)
      (Traction.clean_scaled he.1 (reflected_clean (X.table_clean k)))
  have heq : scaled X.Δ e (reflected (X.table k 0) - wickSign k • X.table k 0) =
      reflected (X.entry k e) - wickSign k • X.entry k e := by
    rw [entry,reflected_scaled]
    simp only [scaled,map_sub,map_smul,smul_sub,smul_comm _ (wickSign k)]
  rw [Grid.op_reverse (g := g) hW hL hZ h₁ h₂,heq,
    g.op_sub hW g.follows_cell hL.le hY (Submodule.smul_mem _ _ hZ) h₂ h₁,
    g.op_smul hW g.follows_cell hL.le hZ h₂ h₁,approx]

theorem value_adjoint (k : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (X.value hW k a b).adjoint = (wickSign k : ℂ) • X.value hW k b a := by
  have hZ := X.templates.clean k 0
  have h := X.high_zero hW
    (Submodule.sub_mem _ (reflected_clean hZ) (Submodule.smul_mem _ _ hZ))
    (X.reflected_low k) hb ha
  have hv := X.vary hW k ha hb (π := fun _ => g.reverseCell) (fun _ _ => g.follows_reverse)
  have hc : Continuous (fun F : H →L[ℂ] H => F.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have hl := ((hc.tendsto _).comp hv).sub ((X.converges hW k hb ha).const_smul (wickSign k : ℂ))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl.congr' (X.reverse_error hW k ha hb)) h)

end Column

theorem germ_real : (germ hW X).Real := by
  intro k a b ha hb v w
  rw [germ_op,germ_op,_root_.smul_apply,_root_.smul_apply,inner_smul_right,inner_smul_left,
    ← ContinuousLinearMap.adjoint_inner_left,X.value_adjoint hW k ha hb,_root_.smul_apply,inner_smul_left]
  fin_cases k <;> simp [phase,wickSign]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
