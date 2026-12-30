module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Monomial
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Ring

/-! Extension of the shell Ward identity by linearity to every small
table, hence to every stress entry of sufficiently small scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {w : Word} {Y Z : Table} {a b : Fin 3 → Fin 3 → Point 2 × Point 2 → ℝ}

theorem collar_continuous (i : Fin 3) : Continuous fun y => fderiv ℝ collar y (axis i) :=
  ((show ContDiff ℝ ∞ ⇑collar from collar.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const

theorem Obeys.integrable (h : Obeys s T W w Y a) {v : Point 2} (hv : v ∈ closedBall base reach)
    (j : Fin 3) : IntegrableOn (fun y => ∑ i, fderiv ℝ collar y (axis i) * a i j (y,v)) shell := by
  refine ContinuousOn.integrableOn_compact shell_compact (continuousOn_finsetSum _ fun i _ => ?_)
  refine (collar_continuous i).continuousOn.mul ?_
  exact (h.continuous i j).comp (f := fun y => (y,v)) (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hy => ⟨hy,hv⟩)

theorem Obeys.add (h : Obeys s T W w Y a) (k : Obeys s T W w Z b) : Obeys s T W w (Y+Z) (a+b) := by
  refine ⟨fun i j => (h.continuous i j).add (k.continuous i j),fun i j y hy v hv => ?_,fun v hv j => ?_⟩
  · simpa only [map_add,mul_add,inner_add_left,Pi.add_apply] using
      (h.limit i j y hy v hv).add (k.limit i j y hy v hv)
  · simp only [map_add,inner_add_left,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    rw [integral_add (h.integrable hv j) (k.integrable hv j)]
    exact (h.move v hv j).add (k.move v hv j)

theorem Obeys.smul (h : Obeys s T W w Y a) (r : ℝ) : Obeys s T W w (r • Y) (r • a) := by
  refine ⟨fun i j => (continuousOn_const (c := r)).smul (h.continuous i j),fun i j y hy v hv => ?_,fun v hv j => ?_⟩
  · simpa only [map_smul,mul_smul_comm,real_inner_smul_left,Pi.smul_apply,smul_eq_mul] using
      (h.limit i j y hy v hv).const_mul r
  · simp only [map_smul,real_inner_smul_left,Pi.smul_apply,smul_eq_mul]
    have hd := (h.move v hv j).const_mul r
    rw [← integral_const_mul] at hd
    refine hd.congr_deriv (integral_congr_ae (.of_forall fun y => ?_))
    dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- All the fields of the mark table are contained in one small ball. -/
theorem obeys_table (h : Templates hν F p s T W κ M δ) (ht : Stress s T) (w : Word)
    {Y : Table} (hY : Y ∈ Clean (ball 0 small)) : ∃ a, Obeys s T W w Y a := by
  refine clean_induction (p := fun Y => ∃ a, Obeys s T W w Y a) hY (fun u hu hi => ?_) ?_
    (fun _ _ ⟨a,ha⟩ ⟨b,hb⟩ => ⟨_,ha.add hb⟩) fun r _ ⟨a,ha⟩ => ⟨_,ha.smul r⟩
  · let e := u.equivFin.symm
    have hw : Table.word u = monic (fun k => (e k).val.1) (fun k => (e k).val.2) := by
      rw [Table.word,← Finset.prod_attach]
      exact (Equiv.prod_comp e (fun v : u => (MvPolynomial.X v.val : Table))).symm
    rw [hw]
    exact obeys_monic h ht w _ (fun i j hij => e.injective (Subtype.ext (hi (e i).property (e j).property hij)))
      fun i => mem_ball_zero_iff.mp (hu _ (e i).property)
  · refine ⟨0,fun _ _ => continuousOn_const,fun i j y _ v _ => ?_,fun v _ j => ?_⟩
    · simp
    · simp only [map_zero,inner_zero_left,Pi.zero_apply,mul_zero,Finset.sum_const_zero,integral_zero]
      exact hasDerivAt_const _ _

theorem Scene.obeys (S : Scene hν s T W κ M δ m X U K Λ) (w : Word) {e : ℝ}
    (he : 0 < e) (he' : 2*e < small) (μ : Mark) : ∃ a, Obeys s T W w (seed Δ W e μ) a := by
  obtain ⟨_,_,h⟩ := seed_price S.raw S.probe S.cluster S.templates small_pos
  exact obeys_table S.templates S.stress w (h e he he' μ).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
