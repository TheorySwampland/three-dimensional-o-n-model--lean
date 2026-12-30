module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Join
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The shell Ward identity for one monomial, including its comparison
with the radial scalar product. -/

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

theorem frame_inner {v : Point 2} (hv : dist v base ≤ unit/512) :
    ball v small ⊆ Inner (0 : Point 2) 1 := by
  have hu := unit_pos
  have hu₁ : unit ≤ 1 := by unfold unit; norm_num
  have hs := small_pos
  intro x hx
  refine inner_mono (by linarith only [hu,hu₁] : unit/32 ≤ 1) (near_base ?_)
  exact (dist_triangle x v base).trans (by rw [mem_ball] at hx; linarith only [hx,hv,hs])

theorem test_monic (s : System Q Δ) (w : Word) (l : Fin n → Fin 2) {z : Config 2 n}
    (hz : Function.Injective z) (hs : ∀ k, ‖z k‖ < small) {v : Point 2} (hv : dist v base ≤ unit/512)
    (hi : Function.Injective (join w z v)) :
    ⟪Table.state (normalizedKernel Q) Δ (place v (monic l z)),vector (magneticExtension (normalizedKernel Q)) Δ w⟫ =
      weight₀ Δ w * normalizedKernel Q _ (Fin.append w.label l) (join w z v) := by
  have hc : monic l z ∈ Clean (ball 0 small) := clean_monic _ hz fun k => mem_ball_zero_iff.mpr (hs k)
  rw [test_word s w (clean_mono (frame_inner hv) (place_ball hc)),place_monic,← monic_append]
  exact congrArg (weight₀ Δ w * ·) (value_monic (symmetric s.geometry.conformal) (Fin.append w.label l) hi)

/-- One small stress table in the shell and a monomial near the base. -/
theorem insert_join (h : Templates hν F p s T W κ M δ) (w : Word) (l : Fin n → Fin 2)
    {z : Config 2 n} (hz : Function.Injective z) (hs : ∀ k, ‖z k‖ < small)
    {v y : Point 2} (hv : dist v base ≤ reach) (hy : y ∈ shell) (i j : Fin 3) :
    Tendsto (fun e => ⟪Table.state (normalizedKernel Q) Δ (place y (scaled Δ e (W i j)) * place v (monic l z)),
      vector (magneticExtension (normalizedKernel Q)) Δ w⟫) (𝓝[>] 0)
        (𝓝 (weight₀ Δ w * evaluate (magneticExtension (normalizedKernel Q)) Δ (Fin.append w.label l)
          y (join w z v) (T i j).val)) := by
  have hu := unit_pos
  have hW : W i j ∈ Clean (Inner 0 unit) := clean_mono (inner_mono (by linarith only [hu])) (h.clean i j)
  have hf := insert_word s (T i j).property.1 hW (h.low i j) (Fin.append w.label l)
    (shell_injective w hz hs hv hy)
  refine (hf.const_mul _).congr' ?_
  have hsm := small_pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < small/2 by linarith only [hsm])] with e he
  have hc : monic l z ∈ Clean (ball 0 small) := clean_monic _ hz fun k => mem_ball_zero_iff.mpr (hs k)
  have ht := scaled_ball h i j he.1 (show 2*e < small by linarith only [he.2])
  have hdis : Disjoint (ball y small) (ball v small) :=
    ball_disjoint_ball (by linarith only [shell_apart hy hv,hsm])
  have hin := clean_mono (Set.union_subset (frame_inner (mem_closedBall.mp hy.1)) (frame_inner (reach_near hv)))
    (clean_mul (place_ball ht) (place_ball hc) hdis)
  rw [test_word s w hin,place_monic,join,monic_append,mul_left_comm]

/-- Every monomial near the base obeys the Ward identity. -/
theorem obeys_monic (h : Templates hν F p s T W κ M δ) (ht : Stress s T) (w : Word) (l : Fin n → Fin 2)
    {z : Config 2 n} (hz : Function.Injective z) (hs : ∀ k, ‖z k‖ < small) :
    ∃ a, Obeys s T W w (monic l z) a := by
  let g := magneticExtension (normalizedKernel Q)
  let L := Fin.append w.label l
  let a (i j : Fin 3) (u : Point 2 × Point 2) := weight₀ Δ w * evaluate g Δ L u.1 (join w z u.2) (T i j).val
  refine ⟨a,fun i j => ?_,fun i j y hy v hv => insert_join h w l hz hs (mem_closedBall.mp hv) hy i j,?_⟩
  · intro u hu
    have he := evaluate_smooth s.geometry.conformal s.geometry.bounded (T i j).property.1 L
      (p := (u.1,join w z u.2)) (shell_injective w hz hs (mem_closedBall.mp hu.2) hu.1)
    have hc : Continuous fun u : Point 2 × Point 2 => (u.1,join w z u.2) :=
      continuous_fst.prodMk ((join_continuous w z).comp continuous_snd)
    exact (continuousAt_const.mul (he.continuousAt.comp (f := fun q : Point 2 × Point 2 => (q.1,join w z q.2))
      (hc.continuousAt (x := u)))).continuousWithinAt
  intro v hv j
  have hv' := mem_closedBall.mp hv
  have hd := (ht.join_derivative w L hz hs hv' j).const_mul (weight₀ Δ w)
  rw [← integral_const_mul] at hd
  refine (hd.congr_deriv (integral_congr_ae (.of_forall fun y => ?_))).congr_of_eventuallyEq ?_
  · dsimp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · have h₁ : Tendsto (fun t : ℝ => v + t • axis j) (𝓝 0) (𝓝 v) := by
      simpa using (show Continuous fun t : ℝ => v + t • axis j from by fun_prop).continuousAt (x := 0) |>.tendsto
    have h₂ : dist v base < unit/512 := by
      have hu := unit_pos
      unfold reach at hv'
      linarith only [hv',hu]
    filter_upwards [(h₁.dist tendsto_const_nhds).eventually_lt_const h₂,
      eventually_injective (join_injective w hz hs hv') ((join_continuous w z).continuousAt.tendsto.comp h₁)] with t ht' hi
    exact test_monic s w l hz hs ht'.le hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
