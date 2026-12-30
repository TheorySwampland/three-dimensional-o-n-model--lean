module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Identity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A derivative in the position of the leading mark, with the same
fixed charge formula for a spin and for a stress entry. -/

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

variable {χ : Point 2 → ℝ} {x : Point 2} {z : Config 2 n}

theorem exists_screen (hx : Free₀ R₀ (Fin.cons x z)) : ∃ χ, Screen R₀ x z χ := by
  obtain ⟨R,h⟩ := clearing hx
  have ho : 0 < R/4 := by have := h.pos; positivity
  have hv := shrink_screen h ho (by linarith only [h.pos]) base_reach
  rw [frameMap_base] at hv
  exact ⟨_,hv⟩

theorem Screen.local_move (h : Screen R₀ x z χ) : ∀ᶠ y in 𝓝 x, Screen R₀ y z χ :=
  h.one.eventually_nhds.mono fun _ hy => ⟨h.smooth,h.compact,h.safe,hy⟩

theorem Screen.path (h : Screen R₀ x z χ) (j : Fin 3) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, |u| ≤ reach → ∀ r ∈ Set.Icc (0:ℝ) 1,
      Screen R₀ (x + (r*(d*u)) • axis j) z χ := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp h.local_move
  filter_upwards [Ioo_mem_nhdsGT hε] with d hd u hu r hr
  refine hb (mem_ball.mpr ?_)
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,axis,Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs,
    abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_pos hd.1]
  have hu' : reach ≤ 1 := by unfold reach unit; norm_num
  exact ((mul_le_of_le_one_left (mul_nonneg hd.1.le (abs_nonneg u)) hr.2).trans
    (mul_le_of_le_one_right hd.1.le (hu.trans hu'))).trans_lt hd.2

/-- The derivative is the charge of the coordinate translation at this mark. -/
theorem Screen.derivative (h : Screen R₀ x z χ) (S : Scene hν s T W κ M δ m X U K Λ)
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
    have h₂ := charge_continuous S (Fin.cons μ η) h.smooth h.compact (z := Fin.cons (y t) z)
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
  rw [effect_shift S hr hd.1 hd' η μ j hu] at heq
  have hint : (∫ r in Set.Icc (0:ℝ) 1, g (r*(d*u))) = ∫ r in Set.Icc (0:ℝ) 1,
      charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons (x + (r*(d*u)) • axis j) z))
        (fun _ => axis j) (shrink x d) := by
    refine setIntegral_congr_fun measurableSet_Icc fun r hrr => ?_
    have h₃ := shrink_screen hr hd.1 hd' (straight_near j hu hrr)
    rw [straight,frameMap_step,mul_left_comm d r u] at h₃
    exact (hm u hu r hrr).compare h₃ S η μ contDiff_const (Killing.constant (axis j))
  rw [zero_smul,add_zero,hint]
  exact heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
