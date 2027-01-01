module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Accumulate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Update

/-! Handle the complete directional drift with one scale, summing after centering and retaining its genuine series limit. -/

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

set_option maxHeartbeats 1350000 in
theorem controlled (hy : PositiveScale l y)
    (hν : IsFreeBoundaryState betaChi ν) (hη : η ≤ (display hν).choose)
    (hp : Update.Ring.Physical ν η) (m D k : ℕ) (hk : 1 ≤ k) (he : 0 < e) :
    ∃ ρ > (0:ℝ), ∀ n : ℕ, ∃ v : ℕ, ∀ᶠ i in l,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
      (hh : Homogeneous z) {H V : Layers A},
      Step ν hc q z η → Decays q (moment D k) e 1 H → Decays q (moment D k) e 1 V →
      Controlled hh hz k ρ (y i^(-(v:ℝ))) (y i^n) (drift hc hq (z := z) D H V) := by
  induction D with
  | zero =>
    refine ⟨1,one_pos,fun n => ⟨0,?_⟩⟩
    filter_upwards [hy.pos] with i hi A _ _ _ _ q z K hc hq hz hh H V _ _ _
    rw [drift,range_zero,sum_empty]
    exact Controlled.zero hh hz hk one_pos (Real.rpow_nonneg hi.le _) (pow_nonneg hi.le _)
  | succ D ih =>
    obtain ⟨d,hd,ht⟩ := ih
    obtain ⟨a,ha,hg⟩ := Variation.result hy hν hη hp m D k hk he one_pos
    obtain ⟨b,hb,C,_,hv⟩ := Variation.estimate hp (screen hν hη) m D (2*k)
      (by omega) he one_pos
    refine ⟨min d a,lt_min hd ha,fun n => ?_⟩
    obtain ⟨u,hu⟩ := ht (n+1)
    obtain ⟨v,hv'⟩ := hg (n+1)
    refine ⟨max u v+1,?_⟩
    filter_upwards [hu,hv',Inset.prices hy u v,Residual.absorb_nat hy (Nat.lt_succ_self n) 2]
      with i hu hv' hp₀ hp₁ A _ _ _ _ q z K hc hq hz hh H V hs hH hV
    rw [moment] at hH hV
    have h₀ := hu hc hq hz hh hs (hH.mono (le_max_left ..) le_rfl le_rfl)
      (hV.mono (le_max_left ..) le_rfl le_rfl)
    have h₁ := hv' hc hq hz hh hs (hH.mono (le_max_right ..) le_rfl le_rfl)
      (hV.mono (le_max_right ..) le_rfl le_rfl)
    have h₂ : Update.Ring.input (D+1) (2*k) ≤ max (moment D k) (Variation.need D (2*k)) :=
      (le_max_left ..).trans (le_max_right ..)
    have h₃ := hv hc hq hz hs (hH.mono h₂ le_rfl le_rfl) (hV.mono h₂ le_rfl le_rfl)
    have h₄ : Controlled hh hz k a (y i^(-(v:ℝ))) (y i^(n+1)) (Variation.gap hc hq z D H V) := by
      refine ⟨?_,h₁⟩
      rw [Variation.centered]
      exact Converges.layers hb ((Tier.zeroMean_decays (by omega) h₃).mono (by omega) le_rfl le_rfl)
    rw [drift,sum_range_succ]
    have h₅ := h₀.add h₄ hk
    rw [two_mul] at hp₁
    exact ⟨h₅.1,h₅.2.mono le_rfl hp₀ hp₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
