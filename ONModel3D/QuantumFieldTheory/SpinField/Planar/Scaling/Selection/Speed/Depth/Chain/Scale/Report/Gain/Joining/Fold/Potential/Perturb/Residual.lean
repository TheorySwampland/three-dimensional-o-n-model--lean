module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Accumulate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Perturb
import Mathlib.Tactic.Abel

/-! Combine the actual field and column residuals without losing their scalar coefficient or changing the summation order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Balance
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Power (extract weight center)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η e D c C : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k : ℕ} {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H V : Layers A}

open Meet (PositiveScale)
open Actual.Polynomial (Converges)

variable {I : Type} {l : Filter I} {y : I → ℝ}
    {hz : ∀ S x, 0 < entries z S x} {hh : Homogeneous z}

theorem affine {X Y : Layers A} (hX : Converges z X (summed z X))
    (hY : Converges z Y (summed z Y)) (a : ℝ) :
    Converges z (X+a • Y) (summed z (X+a • Y)) ∧
      summed z (X+a • Y) = summed z X + a • summed z Y := by
  have h := combine hX hY a
  have he : summed z (X+a • Y) = summed z X + a • summed z Y := h.tsum_eq
  exact ⟨he.symm ▸ h,he⟩

theorem output_converges {R S W : Layers A}
    (hR : Converges z R (summed z R)) (hS : Converges z S (summed z S))
    (hW : Converges z W (summed z W)) (a : ℝ) :
    Converges z (R+a • (S+W)) (summed z (R+a • (S+W))) :=
  (affine hR (summed_add hS hW).1 a).1

variable [Nonempty A]

theorem residual_add {H' V' R S W : Layers A} {a b f ε M : ℝ}
    (hq : ∀ L x, 0 < entries q L x) (h : Homogeneous q)
    (ht : K.push q = z) (hk : 1 ≤ k) (hb : 0 < b) (hc : 0 < c)
    (hH : Converges q H (summed q H)) (hV : Converges q V (summed q V))
    (hH' : Converges z H' (summed z H')) (hV' : Converges z V' (summed z V'))
    (hR : Converges z R (summed z R)) (hS : Converges z S (summed z S))
    (hW : Controlled hh hz k f M ε W)
    (h₀ : Source.Bound z k b ε (summed z H' - advance h hq ht (summed q H) - summed z R))
    (h₁ : Source.Bound z k c ε (summed z V' - advance h hq ht (summed q V) - summed z S))
    (ha : |a| ≤ 1) (hM : 0 ≤ M) :
    ApproxShifts hh hz (2*k) f M (2*ε + 2*ε + ε)
      (summed z (H'+a • V') - advance h hq ht (summed q (H+a • V)) -
        summed z (R+a • (S+W))) := by
  have h₂ := (Residual.scale_approx (by omega) hW.2 (-a)).mono le_rfl
    (mul_le_of_le_one_left hM ((abs_neg a).trans_le ha))
    (mul_le_of_le_one_left h₀.nonneg ((abs_neg a).trans_le ha))
  have h₃ := Residual.norm_bound hz hk hb h₀
  have h₄ := Residual.norm_bound hz hk hc h₁
  have h₅ := NormLE.mono (Tier.lp_smul h₄ a) (mul_le_of_le_one_left (mul_nonneg zero_le_two h₀.nonneg) ha)
  obtain ⟨hs,hs'⟩ := summed_add hS hW.1
  refine h₂.perturb ?_ (by omega)
  rw [(affine hH' hV' a).2,(affine hH hV a).2,(affine hR hs a).2,hs',map_add,map_smul]
  convert h₃.add h₅ (by omega) using 1
  simp only [neg_smul,smul_add,smul_sub]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
