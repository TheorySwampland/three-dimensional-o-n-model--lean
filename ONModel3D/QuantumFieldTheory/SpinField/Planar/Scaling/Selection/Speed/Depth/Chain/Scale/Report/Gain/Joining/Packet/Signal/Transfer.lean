module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Comparison

/-! The trigonometric marker and its masked sum give a bounded continuous signal. Transfer calibration before passing to the trial contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)
open Response.Block (Ready signal)
open scoped Classical Topology

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D V τ z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


open Meet.Restart (Regular)

omit [Fintype I] [Fintype J] in
theorem continuous (hu : Regular U) (ψ : RealTest) (f : I → RealTest) (g : J → RealTest)
    (m : ℕ) (z : ℝ) : Continuous (signal ψ f g m z U) :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((hu a).comp ((Reference.translate i).precomp ℝ).continuous).mul continuous_const))

theorem bounded (U : Reader (A × Tag.Bits))
    (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ) :
    ∃ H, ∀ ω, ‖signal ψ f g m z U ω‖ ≤ H := by
  let w := Recovery.Letter.Restart.Mask.coefficient m (Tag.menu ψ f) g
  let L := fun d => ∑ i ∈ box m, |w d i| * |z|
  have hL (d) : 0 ≤ L d := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hu (ω j) : |(U.law ω).mean (Tag.mark j)| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,Tag.abs_mark,mul_one,abs_of_pos ((U.law ω).positive _),(U.law ω).total]
    exact le_rfl
  refine ⟨∑ d, L d,fun ω =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun d _ => hL d)).mpr fun d => ?_⟩
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (Finset.single_le_sum (f := L) (fun i _ => hL i) (Finset.mem_univ d))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hu _ _)) (abs_nonneg _)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {l : Filter ℕ} {S : ℕ → Ω → Field 2}

theorem transfer [l.NeBot] (hD : 0 < D) (ht : 0 < t) (hV : 0 < V) (hτ : 0 < τ)
    (hb₀ : 0 < b₀) (hu : Regular U) (hs : ∀ i, Continuous (S i))
    (hw : Tendsto (fun i => ν.map (S i)) l (𝓝 μ))
    (ha : ∀ᶠ i in l, Available ν (signal ψ f g m z U ∘ S i) D t V τ b₀ b₁) :
    ∀ᶠ P : FieldLaw 2 in 𝓝 μ, Response.Block.Precise P ψ f g m z t D U b₀ b₁ V τ := by
  obtain ⟨H,hh⟩ := bounded U ψ f g m z
  have hx := continuous hu ψ f g m z
  obtain ⟨b,hb,M,hm,hp⟩ := weak hD ht hV hτ hb₀ hx hh hs hw ha
  filter_upwards [hp] with P hP
  exact extract hD ht hV hτ hb hm hx hP.1 hP.2

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
