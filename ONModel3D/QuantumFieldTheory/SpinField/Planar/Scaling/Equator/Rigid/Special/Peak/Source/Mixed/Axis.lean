module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Axis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-scalar entry of the analytic table agrees on the axis
with the coefficient calibrated by the physical mirror. The same
table exists for the actual primitive of every sampled visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Peak Peak.Wall Peak.Curvature
open Stress.Fixed.Construction.Mesh
open StatisticalMechanics
open Insertion (axisSite axisPoint axis_radius)
open Thermal.Exclusion.Delete.Exterior (radius_limit)

variable {u : Ultrafilter ℕ} {ν : Grid.Law} {t : ℕ → ℝ} {X : ℕ → Observable}

private theorem axis_limit {q N : ℕ → ℕ} {r : ℝ} (hn : Tendsto N u atTop)
    (hq : Tendsto (fun j => (q j : ℝ) / N j) u (𝓝 r)) :
    Tendsto (fun j => Stress.position (mesh (N j)) ∘ ![0, axisSite (q j)]) u
      (𝓝 (![0, axisPoint r] : Config 2 2)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · change Tendsto (fun j => Stress.position (mesh (N j)) 0) u (𝓝 (0 : Point 2))
    refine tendsto_const_nhds.congr fun j => ?_
    funext k
    simp [Stress.position]
  change Tendsto (fun j => Stress.position (mesh (N j)) (axisSite (q j))) u (𝓝 (axisPoint r))
  refine tendsto_pi_nhds.mpr fun k => ?_
  by_cases hk : k = 2
  · subst k
    simp only [axisPoint, Pi.single_eq_same]
    refine (hq.const_mul 2).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with j hj
    simp only [Stress.position, axisSite, Pi.single_eq_same, mesh_val hj, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, div_eq_mul_inv]
    ring
  simp [Stress.position, axisSite, axisPoint, Pi.single_eq_of_ne hk]

theorem Table.axis (A : Table u ν t X) (ht : Tendsto t u atTop)
    {U : ℝ} (hU : AxialLaw u ν (terminal ∘ t) X U) {r : ℝ} (hr : 0 < r) :
    A.H 2 ![none,none] ![0, axisPoint r] = vacuum U (axisPoint r) := by
  have hv : axisPoint r ≠ 0 := by
    intro he
    have hh := congrFun he 2
    simp only [axisPoint, Pi.single_eq_same, Pi.zero_apply] at hh
    exact (mul_pos two_pos hr).ne' hh
  have hy : Function.Injective (![0, axisPoint r] : Config 2 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hv, hv.symm]
  have hn := tendsto_terminal.comp ht
  have hq := radius_limit hn hr
  have hl := (A.read ![none,none]).moving hy (axis_limit hn hq)
  rw [vacuum, axis_radius hr]
  refine tendsto_nhds_unique hl ((hU r hr _ hq).congr fun j => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h₀ : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by funext p; simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp only [QFTInfra.LatticeMaximalCorrelation.shift, Fin.prod_univ_two, slots,
    Matrix.cons_val_zero, Matrix.cons_val_one, slot, h₀, axisSite, Function.comp_apply]

open Equator.Quiet.Profile.Primitive (Family Control)

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {V : ℝ → Fin 3 → Observable} {A : ℝ → ℝ → ℝ → Observable} {g : Control}

theorem visit_table (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (h : Family g ν Y O' V b t₀ E.β τ A) (hO : O ⊆ O')
    (hz : ∀ n, Sample.Valid E (z n)) (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop) :
    Nonempty (Table u ν (fun i => (z i).j) (stepReading E z (atVisit A z))) := by
  have hj : Tendsto (fun i => ((z i).j : ℝ)) u atTop :=
    (tendsto_atTop_mono (fun i => (hz i).depth_le) hd).mono_left hu
  exact table hν ht hj (primitive_price hz hd hv g.rate
    (visit_primitive h hO hz hd hv) g.cost_pos hu)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
