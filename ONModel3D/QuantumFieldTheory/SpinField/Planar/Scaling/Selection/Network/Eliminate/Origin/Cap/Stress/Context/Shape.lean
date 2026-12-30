module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Stage
import Mathlib.Tactic.Linarith

/-! Symmetry, zero trace and continuity of the stress in mixed readings
with a wall input and any finite number of marks. -/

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

open Planar.Stress (Tensor)

variable {x : Point 2} {z : Config 2 n}

/-- The stress at an additional point. -/
def tensorAt (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (η : Fin n → Mark)
    (z : Config 2 n) (x : Point 2) : Tensor :=
  Matrix.of fun i j => mean Λ Δ W (Fin.cons (.inr (i,j)) η) (Fin.cons x z)

theorem tensorAt_apply (η : Fin n → Mark) (z : Config 2 n) (x : Point 2) (i j : Fin 3) :
    tensorAt Λ Δ W η z x i j = mean Λ Δ W (Fin.cons (.inr (i,j)) η) (Fin.cons x z) := rfl

theorem template_clean (h : Templates hν F p s T W κ M δ) (i j : Fin 3) :
    W i j ∈ Clean (Inner 0 unit) :=
  clean_mono (inner_mono (by linarith only [unit_pos])) (h.clean i j)

theorem Scene.entry_limit (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) (i j : Fin 3) :
    Tendsto (fun e => Λ (place x (scaled Δ e (W i j)) * array Δ W (fun _ => e) η z))
      (𝓝[>] 0) (𝓝 (tensorAt Λ Δ W η z x i j)) := by
  have ht := (S.limit (Fin.cons (.inr (i,j)) η) hx).comp (fine_cons tendsto_id fine_diagonal)
  refine ht.congr fun e => ?_
  exact congrArg Λ (array_cons e (fun _ => e) (.inr (i,j)) η x z)

theorem Scene.tensor_symmetric (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) : (tensorAt Λ Δ W η z x).IsSymm := by
  ext i j
  change tensorAt Λ Δ W η z x j i = tensorAt Λ Δ W η z x i j
  have hY := Submodule.sub_mem _ (template_clean S.templates j i) (template_clean S.templates i j)
  have hz := S.zero_response hx η hY (by
    rw [map_sub,map_sub,S.templates.low,S.templates.low,S.stress.covariant.symmetric,sub_self])
  refine sub_eq_zero.mp (tendsto_nhds_unique ((S.entry_limit η hx j i).sub (S.entry_limit η hx i j)) ?_)
  simpa only [scaled,map_sub,smul_sub,sub_mul] using hz

theorem Scene.tensor_trace (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) : (tensorAt Λ Δ W η z x).trace = 0 := by
  have hY : ∑ i, W i i ∈ Clean (Inner 0 unit) := Submodule.sum_mem _ fun i _ => template_clean S.templates i i
  have hz := S.zero_response hx η hY (by
    simp only [map_sum,S.templates.low]
    rw [← Submodule.coe_sum,S.stress.covariant.traceless]
    rfl)
  have ht := tendsto_finsetSum Finset.univ fun i _ => S.entry_limit η hx i i
  refine tendsto_nhds_unique ht ?_
  simpa only [scaled,map_sum,Finset.smul_sum,Finset.sum_mul] using hz

theorem cons_continuous {I : Type*} [TopologicalSpace I] {f : I → Point 2} {g : I → Config 2 n}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a => (Fin.cons (f a) (g a) : Config 2 (n+1)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact hf
  | succ i => exact (continuous_apply i).comp hg

theorem Scene.tensor_continuous (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) : ContinuousAt (fun p : Config 2 n × Point 2 =>
      tensorAt Λ Δ W η p.1 p.2) (z,x) := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  exact (S.continuousAt (Fin.cons (.inr (i,j)) η) hx).comp (x := (z,x))
    (f := fun p : Config 2 n × Point 2 => (Fin.cons p.2 p.1 : Config 2 (n+1)))
    (cons_continuous continuous_snd continuous_fst).continuousAt

theorem Scene.tensor_continuousAt (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (hx : Free₀ R₀ (Fin.cons x z)) : ContinuousAt (tensorAt Λ Δ W η z) x :=
  (S.tensor_continuous η hx).comp (f := fun y => (z,y)) (continuous_const.prodMk continuous_id).continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
