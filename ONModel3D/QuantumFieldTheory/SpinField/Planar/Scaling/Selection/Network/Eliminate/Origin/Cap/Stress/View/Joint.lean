module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Joint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compute the joint derivative by moving one marked point at a time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {χ : Point 2 → ℝ} {x : Point 2} {z : Config 2 n}

/-- The derivative is the charge of the coordinate translation at this mark. -/
theorem Screen.derivative_view (h : Screen R₀ x z χ) (S : View hν F p s T W κ M δ R₀ Λ)
    (η : Fin n → Mark) (μ : Mark) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => lone Λ Δ W η z μ (x + t • axis j))
      (charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) (fun _ => axis j) χ) 0 := by
  obtain ⟨R,hr⟩ := clearing h.free
  obtain ⟨C,_,hb⟩ := S.shift_bound hr
  let y (t : ℝ) := x + t • axis j
  let g (t : ℝ) := charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons (y t) z)) (fun _ => axis j) χ
  have h₀ : y 0 = x := by simp [y]
  have hc : Continuous y := by unfold y; fun_prop
  have hg : ∀ᶠ t in 𝓝 0, ContinuousAt g t := by
    have ht := hc.tendsto 0
    rw [h₀] at ht
    filter_upwards [ht.eventually h.local_move] with t h₁
    have h₂ := charge_continuous_view S (Fin.cons μ η) h.smooth h.compact (z := Fin.cons (y t) z)
      (fun _ hy => h₁.slope hy) (V := fun _ => axis j) continuous_const
    exact h₂.comp (x := t) (f := fun t => (Fin.cons (y t) z : Config 2 (n+1)))
      (cons_continuous hc continuous_const).continuousAt
  have he : g 0 = charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) (fun _ => axis j) χ := by
    rw [show g 0 = charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons (y 0) z)) (fun _ => axis j) χ from rfl,h₀]
  rw [← he]
  refine deriv_of_frame hg (C := C) ?_
  filter_upwards [h.path j,Ioo_mem_nhdsGT (half_pos hr.pos),Ioo_mem_nhdsGT zero_lt_one] with d hm hd h₁ u hu
  have hd' : 2*d < R := by linarith only [hd.2]
  have heq := hb hd.1 hd' h₁.2.le η μ j u hu
  rw [effect_shift_view S hr hd.1 hd' η μ j hu] at heq
  have hint : (∫ r in Set.Icc (0:ℝ) 1, g (r*(d*u))) = ∫ r in Set.Icc (0:ℝ) 1,
      charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons (x + (r*(d*u)) • axis j) z))
        (fun _ => axis j) (shrink x d) := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hrr => ?_
    have h₃ := shrink_screen hr hd.1 hd' (straight_near j hu hrr)
    rw [straight,frameMap_step,mul_left_comm d r u] at h₃
    exact (hm u hu r hrr).compare_view h₃ S η μ contDiff_const (Killing.constant (axis j))
  rw [zero_smul,add_zero,hint]
  exact heq

end

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

theorem pivot_derivative_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin (n+1) → Mark)
    {z : Config 2 (n+1)} (hz : Free₀ R₀ z) {i : Fin (n+1)} (j : Fin 3)
    {χ : Point 2 → ℝ} (h : Screen R₀ (z i) (z ∘ i.succAbove) χ) :
    HasDerivAt (fun t : ℝ => mean Λ Δ W η (z + t • (Pi.single i (axis j) : Config 2 (n+1))))
      (charge (tensorAt Λ Δ W η z) (fun _ => axis j) χ) 0 := by
  rw [pivot_charge_view S η h hz]
  refine (h.derivative_view S (η ∘ i.succAbove) (η i) j).congr_of_eventuallyEq ?_
  have hc : Tendsto (fun t : ℝ => z + t • (Pi.single i (axis j) : Config 2 (n+1))) (𝓝 0) (𝓝 z) := by
    have h : Continuous (fun t : ℝ => z + t • (Pi.single i (axis j) : Config 2 (n+1))) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using h.tendsto 0
  filter_upwards [hc.eventually ((free_open R₀ _).eventually_mem hz)] with t ht
  have he : (z + t • (Pi.single i (axis j) : Config 2 (n+1))) ∘ i.succAbove = z ∘ i.succAbove := by
    funext k
    simp [Fin.succAbove_ne]
  rw [pivot_mean_view S i η ht,he]
  simp

theorem component_regular_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark)
    (k : Fin n × Fin 3) {z : Config 2 n} (hz : Free₀ R₀ z) :
    HasDerivAt (fun t : ℝ => mean Λ Δ W η (z + t • (Pi.single k.1 (axis k.2) : Config 2 n)))
      (component (mean Λ Δ W η) k z) 0 ∧ ContinuousAt (component (mean Λ Δ W η) k) z := by
  obtain ⟨i,j⟩ := k
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨χ,h⟩ := exists_screen (pivot_free i hz)
    have hd := pivot_derivative_view S η hz j h
    refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
    refine (charge_continuous_view S η h.smooth h.compact (z := z)
      (fun _ hy => pivot_slope h hz hy) (V := fun _ => axis j) continuous_const).congr_of_eventuallyEq ?_
    have hc : Continuous (fun u : Config 2 (n+1) => (u ∘ i.succAbove,u i)) :=
      (continuous_pi (fun k => continuous_apply _)).prodMk (continuous_apply i)
    filter_upwards [(free_open R₀ _).eventually_mem hz,hc.continuousAt.eventually h.nearby] with u hu h'
    exact (pivot_derivative_view S η hu j h').deriv

variable {z : Config 2 n}

theorem joint_derivative_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark) (hz : Free₀ R₀ z) :
    HasFDerivAt (mean Λ Δ W η) (∑ i, component (mean Λ Δ W η) i z • coordinate i) z :=
  coordinate_derivative (I := Fin n × Fin 3) (E := Config 2 n) (D := component (mean Λ Δ W η))
    (fun i => Pi.single i.1 (axis i.2)) coordinate reconstruct (free_open R₀ n)
    (fun i _ h => (component_regular_view S η i h).1) (fun i _ h => (component_regular_view S η i h).2) hz

theorem joint_continuous_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark) (hz : Free₀ R₀ z) :
    ContinuousAt (fderiv ℝ (mean Λ Δ W η)) z := by
  have hc : ContinuousAt (fun u => ∑ i, component (mean Λ Δ W η) i u • coordinate i) z :=
    tendsto_finsetSum _ fun i _ => (component_regular_view S η i hz).2.smul continuousAt_const
  exact hc.congr_of_eventuallyEq (((free_open R₀ n).eventually_mem hz).mono fun _ h =>
    (joint_derivative_view S η h).fderiv)

theorem joint_apply_view (S : View hν F p s T W κ M δ R₀ Λ) (η : Fin n → Mark) (hz : Free₀ R₀ z)
    (v : Config 2 n) : fderiv ℝ (mean Λ Δ W η) z v =
      ∑ i, ∑ j, v i j * component (mean Λ Δ W η) (i,j) z := by
  rw [(joint_derivative_view S η hz).fderiv,Fintype.sum_prod_type]
  simp [coordinate,mul_comm]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
