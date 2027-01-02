module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Exterior.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Origin
import Mathlib.Tactic.Linarith

/-! Sending the compact cutoff to infinity gives the exact sum of the distinct local charges, without contact terms from infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale reflected_scale reflected_word reflected_size)
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Visible.Spin (Family)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open Flux (read formula Slice kernel move)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d r t : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    (s : System Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary G₀ Δ d


variable {U : Point 2 → Point 2}
    (V : Family (Primary (magneticExtension (normalizedKernel Q)) Δ d))

theorem constant (p : Point 2) : Growth (fun _ => p) :=
  fun _ hr _ _ => le_mul_of_one_le_left (abs_nonneg _) hr

theorem linear (R : Tensor) : Growth (Flux.velocity R 0) := by
  intro r hr u b
  have hp : 0 ≤ r := zero_le_one.trans hr
  simp only [Flux.velocity,add_zero,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,
    abs_mul,abs_of_nonneg hp,le_refl]

include s

theorem infinity (hd : 2 ≤ d) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hn : ∀ i, y i ≠ 0) (hU : Growth U) (hu : Continuous U) :
    Tendsto (fun r => localCharge (Flux.kernel G₀ Δ d (fun i j => (V i j).val)) l y U (cutoff r)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := fourth s hd l hy hn
  have hi := integrable C V hu
  have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (∫ u, cost C V U u)
  rw [zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hC,eventually_ge_atTop (1:ℝ)] with r hr hq
  have hp := zero_lt_one.trans_le hq
  rw [localCharge,Flux.move_integral _ 0 hp,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul r⁻¹) (.of_forall fun u => ?_)
  exact (le_inv_mul_iff₀ hp).mpr (bound (V := V) l hq hr hU u)

theorem total (H : Slice G₀ Δ d (fun i j => (V i j).val))
    (hd : 2 ≤ d) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hn : ∀ i, y i ≠ 0) (hU : Growth U) (hu : ContDiff ℝ ∞ U) (hk : Killing U)
    {g : Fin n → Point 2 → ℝ} (hg : ∀ i, Captures (g i) y i) :
    (∑ i, localCharge (Flux.kernel G₀ Δ d (fun i j => (V i j).val)) l y U (g i)) = 0 := by
  have hl := infinity s V hd l hy hn hU hu.continuous
  have hf := H.kernel_fields s.geometry.conformal s.geometry.bounded
  exact tendsto_nhds_unique (hl.congr' (sum _ hf l hy hu hk hg)) tendsto_const_nhds |>.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior
end
