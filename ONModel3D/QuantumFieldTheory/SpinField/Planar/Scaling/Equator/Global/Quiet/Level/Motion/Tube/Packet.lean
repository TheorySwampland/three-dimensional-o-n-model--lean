module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Control
public import UniqueCFT.Analysis.Modular.Bisognano.Packet
public import UniqueCFT.Analysis.Modular.Bisognano.Schwartz
import Mathlib.Tactic.Positivity

/-! Frequency derivatives of a chart packet are sums of chart packets.
The compact analytic weights absorb all position factors and the cutoff
keeps the momentum estimates local to the thickened spectral cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open UniqueCFT.Modular.Bisognano (Cutoff RapidFamily thickening iterated_hol iterated_decay)

variable {m : ℕ} {K S : Set (Flat m)} {P : Phase m} {F : ℂ → Flat m → ℂ}

inductive Packet (P : Phase m) (K S : Set (Flat m)) : (ℂ → Flat m → ℂ) → Prop
  | atom : ∀ {a g}, Cutoff S a → AnalyticWeight K g →
      Packet P K S (fun z p => (a p : ℂ) * P.transform K g z p)
  | add : ∀ {F G}, Packet P K S F → Packet P K S G → Packet P K S (fun z p => F z p + G z p)

namespace Packet

theorem smooth (h : Packet P K S F) : ContDiff ℝ ∞ F.uncurry := by
  induction h with
  | atom ha hg =>
    exact (ofRealCLM.contDiff.comp (ha.smooth.comp contDiff_snd)).mul
      (P.transform_smooth hg.toWeight)
  | add _ _ hf hg => exact hf.add hg

theorem slice (h : Packet P K S F) (z : ℂ) : ContDiff ℝ ∞ (F z) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem entire (h : Packet P K S F) (p : Flat m) : Differentiable ℂ (fun z => F z p) := by
  induction h with
  | atom _ hg => exact (P.transform_entire hg p).const_mul _
  | add _ _ hf hg => exact hf.add hg

theorem derivative (h : Packet P K S F) (i : Fin m) :
    Packet P K S (fun z => partialAt i (F z)) := by
  induction h with
  | @atom a g ha hg =>
    let b (p : Flat m) := fderiv ℝ a p (Pi.single i 1)
    have he : (fun z => partialAt i (fun p => (a p : ℂ) * P.transform K g z p)) =
        fun z p => (b p : ℂ) * P.transform K g z p + a p * P.transform K (P.insert i g) z p := by
      funext z p
      have hf : Differentiable ℝ (P.transform K g z) :=
        ((P.transform_smooth hg.toWeight).comp
          (show ContDiff ℝ ∞ (fun p : Flat m => (z,p)) by fun_prop)).differentiable (by simp)
      have ha' := ofRealCLM.hasFDerivAt.comp p (ha.smooth.differentiable (by simp) p).hasFDerivAt
      have hd := (ha'.mul (hf p).hasFDerivAt).fderiv
      change fderiv ℝ ((ofRealCLM ∘ a) * P.transform K g z) p (Pi.single i 1) = _
      rw [← P.transform_partial hg.toWeight,hd,add_apply,smul_apply,smul_apply,
        smul_eq_mul,smul_eq_mul]
      simp only [b,partialAt,Function.comp_apply,ContinuousLinearMap.comp_apply,ofRealCLM_apply]
      rw [mul_comm (P.transform K g z p),add_comm]
    rw [he]
    exact (atom (ha.derivative i) hg).add (atom ha (P.insert_weight hg i))
  | @add F G h₁ h₂ hf hg =>
    have he (z : ℂ) : partialAt i (fun p => F z p + G z p) =
        fun p => partialAt i (F z) p + partialAt i (G z) p := by
      funext p
      simp only [partialAt,fderiv_fun_add ((h₁.slice z).differentiable (by simp) p)
        ((h₂.slice z).differentiable (by simp) p),add_apply]
    simp_rw [he]
    exact hf.add hg

theorem decay {D : Set ℂ} (hc : Control P D K S) (h : Packet P K S F) (k : ℕ) :
    ∃ C : ℝ, ∀ z ∈ D, ∀ p, ‖p‖ ^ k * ‖F z p‖ ≤ C := by
  induction h with
  | @atom a g ha hg =>
    obtain ⟨B,hB⟩ := hc.rapid hg.toWeight k
    obtain ⟨A,hA⟩ := ha.bound 0
    refine ⟨|A| * |B|,fun z hz p => ?_⟩
    by_cases hp : p ∈ S
    · have hu : ‖a p‖ ≤ A := by simpa using hA p
      rw [norm_mul,Complex.norm_real,mul_left_comm]
      exact mul_le_mul (hu.trans (le_abs_self _)) ((hB _ hz _ hp).trans (le_abs_self _))
        (by positivity) (abs_nonneg _)
    · dsimp only
      rw [image_eq_zero_of_notMem_tsupport (mt (@ha.support p) hp),ofReal_zero,zero_mul,
        norm_zero,mul_zero]
      positivity
  | add _ _ hf hg =>
    obtain ⟨A,hA⟩ := hf
    obtain ⟨B,hB⟩ := hg
    refine ⟨A+B,fun z hz p => ?_⟩
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      ((mul_add _ _ _).trans_le (add_le_add (hA z hz p) (hB z hz p)))

theorem rapid {T : Set ℂ} (h : Packet P K (thickening S) F) (hk : IsCompact K) (hs : S.Nonempty)
    (hneg : ∀ z ∈ T, ∀ p ∈ S, ∀ x ∈ K, (P.angle z p x).re ≤ 0) : RapidFamily F T := by
  refine ⟨h.smooth,iterated_hol (P := Packet P K (thickening S)) (fun _ hf => hf.slice)
    (fun _ hf => hf.derivative) (fun _ hf => hf.entire) h,fun D hD hT => ?_⟩
  have hc := control (P := P) hD hk hs (fun z hz => hneg z (hT hz))
  exact iterated_decay (P := Packet P K (thickening S)) (fun _ hf => hf.slice)
    (fun _ hf => hf.derivative) (fun _ hf => hf.decay hc) h

end Packet
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
