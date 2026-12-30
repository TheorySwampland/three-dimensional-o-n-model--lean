module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Pivot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Coordinate

/-! Joint differentiability in all stress and magnetic positions, including
  continuity of the derivative wherever the marks are separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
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

def component (f : Config 2 n → ℝ) (i : Fin n × Fin 3) (z : Config 2 n) : ℝ :=
  deriv (fun t : ℝ => f (z + t • (Pi.single i.1 (axis i.2) : Config 2 n))) 0

theorem pivot_derivative (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin (n+1) → Mark)
    {z : Config 2 (n+1)} (hz : Free₀ R₀ z) {i : Fin (n+1)} (j : Fin 3)
    {χ : Point 2 → ℝ} (h : Screen R₀ (z i) (z ∘ i.succAbove) χ) :
    HasDerivAt (fun t : ℝ => mean Λ Δ W η (z + t • (Pi.single i (axis j) : Config 2 (n+1))))
      (charge (tensorAt Λ Δ W η z) (fun _ => axis j) χ) 0 := by
  rw [pivot_charge S η h hz]
  refine (h.derivative S (η ∘ i.succAbove) (η i) j).congr_of_eventuallyEq ?_
  have hc : Tendsto (fun t : ℝ => z + t • (Pi.single i (axis j) : Config 2 (n+1))) (𝓝 0) (𝓝 z) := by
    have h : Continuous (fun t : ℝ => z + t • (Pi.single i (axis j) : Config 2 (n+1))) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using h.tendsto 0
  filter_upwards [hc.eventually ((free_open R₀ _).eventually_mem hz)] with t ht
  have he : (z + t • (Pi.single i (axis j) : Config 2 (n+1))) ∘ i.succAbove = z ∘ i.succAbove := by
    funext k
    simp [Fin.succAbove_ne]
  rw [pivot_mean S i η ht,he]
  simp

theorem component_regular (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark)
    (k : Fin n × Fin 3) {z : Config 2 n} (hz : Free₀ R₀ z) :
    HasDerivAt (fun t : ℝ => mean Λ Δ W η (z + t • (Pi.single k.1 (axis k.2) : Config 2 n)))
      (component (mean Λ Δ W η) k z) 0 ∧ ContinuousAt (component (mean Λ Δ W η) k) z := by
  obtain ⟨i,j⟩ := k
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨χ,h⟩ := exists_screen (pivot_free i hz)
    have hd := pivot_derivative S η hz j h
    refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
    refine (charge_continuous S η h.smooth h.compact (z := z)
      (fun _ hy => pivot_slope h hz hy) (V := fun _ => axis j) continuous_const).congr_of_eventuallyEq ?_
    have hc : Continuous (fun u : Config 2 (n+1) => (u ∘ i.succAbove,u i)) :=
      (continuous_pi (fun k => continuous_apply _)).prodMk (continuous_apply i)
    filter_upwards [(free_open R₀ _).eventually_mem hz,hc.continuousAt.eventually h.nearby] with u hu h'
    exact (pivot_derivative S η hu j h').deriv

def coordinate (i : Fin n × Fin 3) : Config 2 n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i.2 : Point 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i.1)

theorem reconstruct (z : Config 2 n) :
    ∑ i : Fin n × Fin 3, coordinate i z • Pi.single i.1 (axis i.2 : Point 2) = z := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (Finset.univ_sum_single z)
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b
  by_cases h : a = i
  · subst a
    simp [coordinate,Finset.sum_apply,axis,Pi.single_apply]
  · simp [h,Finset.sum_apply]

variable {z : Config 2 n}

theorem joint_derivative (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark) (hz : Free₀ R₀ z) :
    HasFDerivAt (mean Λ Δ W η) (∑ i, component (mean Λ Δ W η) i z • coordinate i) z :=
  coordinate_derivative (I := Fin n × Fin 3) (E := Config 2 n) (D := component (mean Λ Δ W η))
    (fun i => Pi.single i.1 (axis i.2)) coordinate reconstruct (free_open R₀ n)
    (fun i _ h => (component_regular S η i h).1) (fun i _ h => (component_regular S η i h).2) hz

theorem joint_continuous (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark) (hz : Free₀ R₀ z) :
    ContinuousAt (fderiv ℝ (mean Λ Δ W η)) z := by
  have hc : ContinuousAt (fun u => ∑ i, component (mean Λ Δ W η) i u • coordinate i) z :=
    tendsto_finsetSum _ fun i _ => (component_regular S η i hz).2.smul continuousAt_const
  exact hc.congr_of_eventuallyEq (((free_open R₀ n).eventually_mem hz).mono fun _ h =>
    (joint_derivative S η h).fderiv)

theorem joint_apply (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark) (hz : Free₀ R₀ z)
    (v : Config 2 n) : fderiv ℝ (mean Λ Δ W η) z v =
      ∑ i, ∑ j, v i j * component (mean Λ Δ W η) (i,j) z := by
  rw [(joint_derivative S η hz).fderiv,Fintype.sum_prod_type]
  simp [coordinate,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
