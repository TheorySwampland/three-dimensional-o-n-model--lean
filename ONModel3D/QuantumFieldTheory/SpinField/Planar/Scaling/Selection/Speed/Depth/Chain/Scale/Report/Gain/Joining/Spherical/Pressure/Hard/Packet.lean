module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Send the physical integral to normal graph measures. The test
identity retains the real price on each point of each color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow MeasureTheory Filter
open Atlas (Cell embed embed_norm)
open QFTInfra.Foundation (Point)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Real (exp)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} (M : Model F)
    {r δ ε : ℝ} {f : SpinTest 2}

variable {M} {z : Atlas.Space} (d : Disk r z) (h : Admissible M r δ)

namespace Disk

def channel (f : SpinTest 2) (i : Fin 2) : N Graph :=
  N.weighted (d.finite h f i) (one M r i) (measurable_one M r i)

theorem channel_eval (f : SpinTest 2) (i : Fin 2) (T : Table.Map Graph) :
    N.eval _ (d.channel h f i) T = ∫ x, d.weightAt M δ f i x * T (one M r i x) :=
  N.eval_weighted ..

theorem actual (f : SpinTest 2) (i : Fin 2) (T : Table.Map Graph) :
    N.eval _ (d.channel h f i) T =
      ∫ x, d.amount M δ f i x * N.eval _ (M.raw r (one M r i x)) T := by
  rw [channel_eval]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [weightAt,Model.raw,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,mul_assoc]

include h in
theorem paired (f : SpinTest 2) (i : Fin 2) (T : Table.Map Graph) :
    Integrable (fun x => d.weightAt M δ f i x * T (one M r i x)) := by
  have hh := N.integrable_pair (d.finite h f i)
    (N.pre (one M r i) (measurable_one M r i) T)
  simp only [N.pre_apply] at hh
  exact hh

def linear (i : Fin 2) : SpinTest 2 →ₗ[ℝ] N Graph where
  toFun f := d.channel h f i
  map_add' f g := by
    refine N.ext fun T => ?_
    rw [map_add,_root_.add_apply,channel_eval,channel_eval,channel_eval,← integral_add
      (d.paired h f i T) (d.paired h g i T)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have he : (f+g) x i = f x i + g x i := rfl
    simp only [weightAt,amount,source,he,mul_add,add_mul]
  map_smul' t f := by
    refine N.ext fun T => ?_
    rw [RingHom.id_apply,map_smul,_root_.smul_apply,smul_eq_mul,channel_eval,channel_eval,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have he : (t • f) x i = t * f x i := rfl
    simp only [weightAt,amount,source,he]
    ring

theorem norm_channel (hf : Small ε f) (i : Fin 2) :
    ‖d.channel h f i‖ ≤ legRate M r δ * ε * ∫ x, d.w x * density x := by
  refine (N.weighted_bound (d.finite h f i) _ _).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (d.finite h f i).abs (d.integrable.const_mul _) (d.bound h hf i)

theorem continuous (i : Fin 2) : Continuous (d.linear h i) := by
  apply continuous_of_continuousAt_zero (d.linear h i)
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun f => norm_nonneg _) (fun f => d.norm_channel h (test_small f) i) ?_
  have ht := (((continuous_test 1).tendsto 0).const_mul (legRate M r δ)).mul_const
    (∫ x, d.w x * density x)
  rwa [map_zero,mul_zero,zero_mul] at ht

def packet : SpinTest 2 →L[ℝ] N Graph :=
  ∑ i, ⟨d.linear h i,d.continuous h i⟩

theorem packet_apply (f : SpinTest 2) : d.packet h f = ∑ i, d.channel h f i := by
  rw [packet,_root_.sum_apply]
  rfl

theorem norm_packet (hε : 0 ≤ ε) (hf : Small ε f) (hz : ‖z‖ = 1) :
    ‖d.packet h f‖ ≤ 2 * (legRate M r δ * ε * (areaCost * (4*r)^3)) := by
  rw [packet_apply]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (d.norm_channel h hf i).trans
    (mul_le_mul_of_nonneg_left (d.mass hz h.pos h.upper) (mul_nonneg
      (legRate_pos M h.pos δ).le hε))) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end Disk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
