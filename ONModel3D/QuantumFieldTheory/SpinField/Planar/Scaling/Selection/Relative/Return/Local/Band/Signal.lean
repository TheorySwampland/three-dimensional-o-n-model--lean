module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Sampling
import Mathlib.Tactic.Linarith

/-! Construct all magnetic-window approximations on one coarse
lattice of boxes. Nonzero terms lie above the compact probe supports,
and the total conditional standard deviation tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Stress
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (place)
open Speed.Depth.Radial.Magnetic.Spin
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m n L : ℕ} {v : Model Q Δ m A}
    {ι : Type} [Fintype ι] {l : ι → Fin 2} {f : ι → RealTest}

structure Signal (v : Model Q Δ m A) (l : ι → Fin 2) (f : ι → RealTest) where
  size : ℕ
  stride : ℕ
  gap : 2 * size < stride
  test : ι → ℕ → Site → (↥(box size) → A) → ℝ
  field : ι → ℕ → Radial.Ambient Q
  support : ∀ i N j, test i N j ≠ 0 → Unity.center stride N j ∈ tsupport ⇑(f i)
  mean_eq : ∀ i N, ⇑(field i N) =ᵐ[(normalizedLaw Q).toMeasure]
    fun ω => ∑ j ∈ box N, mean v.W size (test i N j) (Meet.Restart.shift (stride • j) ω)
  error : ∀ i, Tendsto (fun N => √(∑ j : ↥(box N), ‖test i N j.val‖ ^ 2))
    atTop (𝓝 0)
  limit : ∀ i, Tendsto (fun N => place v.system 0 (Unity.mesh N) (field i N))
    atTop (𝓝 (leg v.system (l i) (f i)))

def contribution (g : (↥(box n) → A) → ℝ) (Δ : ℝ) (L : ℕ)
    (u : RealTest) (N : ℕ) (j : Site) :=
  side N ^ (Δ-3) • weights u L N j • g

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem contribution_error (g : (↥(box n) → A) → ℝ) (hΔ : Δ < 1)
    (L : ℕ) (u : RealTest) :
    Tendsto (fun N => √(∑ j : ↥(box N), ‖contribution g Δ L u N j.val‖ ^ 2))
      atTop (𝓝 0) := by
  let R := SchwartzMap.seminorm ℝ 0 0 u * ‖g‖
  have hR : 0 ≤ R := mul_nonneg (apply_nonneg _ _) (norm_nonneg _)
  have ht : Tendsto (fun N => side N^(Δ-1)*R) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < 1-Δ by linarith)).comp side_top).mul_const R
    simpa only [Function.comp_apply,zero_mul,neg_sub] using h
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun N => ?_) ht
  refine (Real.sqrt_le_sqrt ?_).trans
    (Speed.Depth.Radial.Magnetic.Spin.sqrt_volume (N := N) hR Δ)
  calc
    _ ≤ ∑ _j : ↥(box N), (side N ^ (Δ-3) * R)^2 := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [contribution,norm_smul_of_nonneg (Real.rpow_nonneg (side_pos N).le _),norm_smul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (weight_bound u L N j.val) (norm_nonneg _))
        (Real.rpow_nonneg (side_pos N).le _)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]

theorem contribution_mean (v : Model Q Δ m A) (g : (↥(box n) → A) → ℝ)
    (L : ℕ) (u : RealTest) (N : ℕ) :
    ⇑(weighed v.system ((v.cylinder g).vector v.system).val L (weights u L) N) =ᵐ[
      (normalizedLaw Q).toMeasure] fun ω => ∑ j ∈ box N,
      mean v.W n (contribution g Δ L u N j) (Meet.Restart.shift (L • j) ω) := by
  refine (weighed_ae v.system (v.cylinder g) L (weights u L) N).trans ?_
  refine Eventually.of_forall fun ω => ?_
  simp only [mean,contribution,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
