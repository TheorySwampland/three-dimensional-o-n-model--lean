module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Zero
import Mathlib.Tactic.Linarith

/-! Symmetry, trace and joint continuity of the stress tensor with an observer. -/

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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

open Planar.Stress (Tensor)

variable {x : Point 2} {z : Config 2 n}

theorem View.entry_limit (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) (i j : Fin 3) :
    Tendsto (fun e => Λ (place x (scaled Δ e (W i j)) * array Δ W (fun _ => e) η z))
      (𝓝[>] 0) (𝓝 (tensorAt Λ Δ W η z x i j)) := by
  have ht := (S.limit (Fin.cons (.inr (i,j)) η) hx).comp (fine_cons tendsto_id fine_diagonal)
  refine ht.congr fun e => ?_
  exact congrArg Λ (array_cons e (fun _ => e) (.inr (i,j)) η x z)

theorem View.tensor_symmetric (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) : (tensorAt Λ Δ W η z x).IsSymm := by
  ext i j
  change tensorAt Λ Δ W η z x j i = tensorAt Λ Δ W η z x i j
  have hY := Submodule.sub_mem _ (template_clean S.templates j i) (template_clean S.templates i j)
  have hz := S.zero_response hx η hY (by
    rw [map_sub,map_sub,S.templates.low,S.templates.low,S.stress.covariant.symmetric,sub_self])
  refine sub_eq_zero.mp (tendsto_nhds_unique ((S.entry_limit η hx j i).sub (S.entry_limit η hx i j)) ?_)
  simpa only [scaled,map_sub,smul_sub,sub_mul] using hz

theorem View.tensor_trace (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) : (tensorAt Λ Δ W η z x).trace = 0 := by
  have hY : ∑ i, W i i ∈ Clean (Inner 0 unit) := Submodule.sum_mem _ fun i _ => template_clean S.templates i i
  have hz := S.zero_response hx η hY (by
    simp only [map_sum,S.templates.low]
    rw [← Submodule.coe_sum,S.stress.covariant.traceless]
    rfl)
  have ht := tendsto_finsetSum Finset.univ fun i _ => S.entry_limit η hx i i
  refine tendsto_nhds_unique ht ?_
  simpa only [scaled,map_sum,Finset.smul_sum,Finset.sum_mul] using hz

theorem View.tensor_continuous (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) : ContinuousAt (fun p : Config 2 n × Point 2 =>
      tensorAt Λ Δ W η p.1 p.2) (z,x) := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  exact (S.continuousAt (Fin.cons (.inr (i,j)) η) hx).comp (x := (z,x))
    (f := fun p : Config 2 n × Point 2 => (Fin.cons p.2 p.1 : Config 2 (n+1)))
    (cons_continuous continuous_snd continuous_fst).continuousAt

theorem View.tensor_continuousAt (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) : ContinuousAt (tensorAt Λ Δ W η z) x :=
  (S.tensor_continuous η hx).comp (f := fun y => (z,y)) (continuous_const.prodMk continuous_id).continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
