module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Last
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restore both amplitudes in the displaced panel bound,
including the full homogeneity factor of the input field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset Reference UniqueCFT.Report Filter MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update (Layers posterior)
open Actual.Update.Ring (input input_two input_le span span_pos moment_iff Step start)
open Actual.Update.Dual (reading reading_apply Priced)
open Reverse (normAt normAt_nonneg normAt_mono lift mass)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m N n s l r a d k M : ℕ} {u v : Site}
    {H : Layers A} {δ D c C ρ B : ℝ} {ν : ProbabilityMeasure Ω}

variable {η : ℝ}

set_option maxHeartbeats 1400000 in
theorem extend (hν : IsFreeBoundaryState betaChi ν) (hr : Update.Ring.Physical ν η)
    (m d k a : ℕ) (hm : 0 < m) (hk : 0 < k) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ R : ℕ,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {N : ℕ} {F : Reverse.Row A N} {B D : ℝ} {H : Layers A},
      Step ν hc q z η → Step ν hc q z (display hν).choose → Homogeneous z →
      0 ≤ B → Priced z k a B F → 0 < D → Decays q (input d k) δ D H →
      ∀ {n M l : ℕ} {u : Site}, R ≤ M → Margin d n M → u ∈ box l →
      let s := size m d l M
      2*s ≤ N → ∀ (hn : n ≤ M) (hv : τ (width m • u) (box n) ⊆ box N)
        (hu : τ u (box M) ⊆ box N) (f : Reverse.Test A n),
        |reading hc hq d H F (place hv f) -
          F (place hu (posterior hc hq M d H (lift hn f)))| ≤
          D^d*(B*(1+((2*s:ℕ):ℝ))^a*(C*exp (-(c*M))))*normAt q (input d k) f := by
  obtain ⟨c,hc',C,hC,R,h⟩ := localize hν hr m d k a hm hk hd
  refine ⟨c,hc',C,hC,R,?_⟩
  intro A _ _ _ _ q z K hc hq hz N F B D H ht ht' hh hB hp hD hH n M l u hM hi hx s hs hn hv hu f
  let G := (reading hc hq d H F).comp (place hv) -
    (reading hc hq d H (F.comp (place hu))).comp (lift hn)
  refine Update.Dual.unit hq ((input_two d hk).trans (input_le _ _)) G (fun g hg => ?_) f
  let V := D⁻¹ • H
  have hV : Decays q (input d k) δ 1 V := by
    simpa only [abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne'] using hH.scale D⁻¹
  have he := h hc hq hz ht ht' hh hB hp hV hM hi hx hs hn hv hu g hg
  have hf : H = D • V := (smul_inv_smul₀ hD.ne' H).symm
  unfold G
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,hf,
    Update.Clip.reading_scale hc hq d V F D,
    Update.Clip.reading_scale hc hq d V (F.comp (place hu)) D,LinearMap.smul_apply,
    LinearMap.smul_apply,← smul_sub,smul_eq_mul,abs_mul,abs_of_pos (pow_pos hD d)]
  exact mul_le_mul_of_nonneg_left he (pow_pos hD _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
