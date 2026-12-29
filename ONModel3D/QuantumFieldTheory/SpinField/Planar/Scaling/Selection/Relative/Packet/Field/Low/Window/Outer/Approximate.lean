module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Outer.Integral
public import Mathlib.MeasureTheory.Integral.Pi

/-! Exterior window approximation in the norm of the radial space.
The original product density retains unit mass before inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window.Outer

open Critical MeasureTheory Filter Stress QFTInfra.Foundation QFTInfra.CFT
open Stress.Multiple.Expansion.Window (Block)
open Stress.Insertion.Radial (Good state state_smooth external exterior_ne scale_smooth
  inv_continuousAt)
open Stress.Shear.Net.Window (radial exterior_inner)
open Stress.Shear.Positive (outside)
open Metric
open scoped Topology RealInnerProductSpace Classical

variable {n : ℕ} {x : Config 2 n} {δ Δ ε : ℝ} {K : Critical.Interaction.Kernel 2}

theorem approximate (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hi : Function.Injective x) (ho : ∀ i, 1 < radius (x i))
    (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ f : Fin n → RealTest,
      (∀ i, ∀ y ∈ tsupport ⇑(f i), dist y (x i) ≤ δ) →
      (∀ i y, 0 ≤ f i y) → (∀ i, (∫ y, f i y) = 1) →
      Stress.Shear.Net.Window.Exterior (Block.mk n l f) ∧
        ‖radial K Δ ((Block.mk n l f).invert Δ) - outside K Δ l x‖ < ε := by
  have ht := Metric.tendsto_nhds.mp (continuous hc l hi ho).tendsto
    (ε/2) (half_pos he)
  have h₀ : ∀ᶠ y in 𝓝 x, Function.Injective y :=
    (Stress.Fixed.Construction.isOpen_injective_config n).mem_nhds hi
  have h₁ : ∀ᶠ y : Config 2 n in 𝓝 x, ∀ i, 1 < radius (y i) :=
    eventually_all.mpr fun i =>
      ((Geometry.continuous_radius.comp (continuous_apply i)).tendsto x).eventually_const_lt (ho i)
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (h₀.and h₁) ht)
  refine ⟨δ,hd,fun f hf hp hm => ?_⟩
  have hv := exterior hd (x := x) (fun y hy => (hδ hy).1) l f hf
  refine ⟨hv,?_⟩
  let w (y : Config 2 n) := ∏ i, f i (y i)
  let v := outside K Δ l x
  have hw : Integrable w := by
    have hu : HasCompactSupport w := by
      refine (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal ?_ isClosed_closedBall
      intro y hy
      exact (dist_pi_le_iff hd.le).mpr fun i => hf i _ (subset_tsupport _
        (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i (Finset.mem_univ i)))
    exact Continuous.integrable_of_hasCompactSupport
      (continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)) hu
  have hm' : (∫ y, w y) = 1 := by
    rw [show (∫ y, w y) = ∏ i, ∫ z, f i z from
      integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2) (fun i => ⇑(f i))]
    exact Finset.prod_eq_one fun i _ => hm i
  have h₂ : Integrable (fun y => w y • outside K Δ l y) := integrable hc hv
  rw [vector hc hv]
  change ‖(∫ y, w y • outside K Δ l y) - v‖ < ε
  have h₃ : (∫ y, w y • v) = v := by rw [integral_smul_const,hm',one_smul]
  rw [← h₃,← integral_sub h₂ (hw.smul_const v)]
  have hb (y : Config 2 n) :
      ‖w y • outside K Δ l y - w y • v‖ ≤ w y * (ε/2) := by
    by_cases hy : w y = 0
    · simp [hy]
    have hd' : y ∈ closedBall x δ :=
      (dist_pi_le_iff hd.le).mpr fun i => hf i _ (subset_tsupport _
        (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i)))
    have hx' : dist (outside K Δ l y) v < ε/2 := (hδ hd').2
    rw [dist_eq_norm] at hx'
    have hw' : 0 ≤ w y := Finset.prod_nonneg fun i _ => hp i _
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hw']
    exact mul_le_mul_of_nonneg_left hx'.le hw'
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.mul_const (ε/2))
    (Eventually.of_forall hb)) ?_
  rw [integral_mul_const,hm',one_mul]
  exact half_lt_self he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window.Outer
end
