module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

/-! A common stopping rule suffices for the two kinds of paths.
Either the rejected field mass pays for the hit or the ordinary
continuation time gives a fixed power saving. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

open MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length.Weak (ghost level level_pos target reach reach_finite)
open Scaling.Thermal.Length.Weak.Loss (kept kept_le)
open Scaling.Thermal.Length.Weak.Choose
open Label.Diagonal (terminalCost terminalCost_pos)
open Jump (mean normal normal_pos premium)
open Current.Field.Time
open scoped ENNReal

def rate (c e ξ K C : ℝ) (L : ℕ) :=
  premium L * Real.sqrt (terminalCost K (2/ξ) e (c/1372) * Jump.factor L * C)

def ceiling (c e ξ K C T : ℝ) (L B s t : ℕ) :=
  max (2 * (C * ((s:ℝ)/t)^(B+8)))
    (rate c e ξ K C L * ((s:ℝ)/t)^(-(9/140):ℝ) * T)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)
    (P : Site → I) (p : I → Site) (a : I) (q : Option I → ℝ)
    {D : (Option I → ℝ) → ℝ} {c d e ξ K T f C : ℝ} {s t n L B : ℕ}

theorem step (ht : 1 ≤ t) (hL : 6 ≤ L) (hw : width L*t ≤ s)
    (hn : 1 ≤ n) (hn' : n*(8*t) ≤ s) (hn'' : s ≤ n*(16*t))
    (hc : 0 < c) (he : 0 < e) (hK : 1 ≤ K) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hy : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * Scaling.Thermal.Length.X betaChi t ≤
      c/8 * Scaling.Thermal.Length.X betaChi s)
    (hq : 0 ≤ q) (hv : 0 < q none) (hv' : q none ≤ 1) (hp : 0 < f)
    (hf : f ≤ level betaChi t * Real.sqrt (q none)) (ha : p a ∉ box (3*s))
    (hedge : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (hD : Measurable D) (hD' : Antitone D) (h : Tested G S hh P p q c d e K T f s t L D)
    (hkeep : reach (ghost G S hh) q (some a) none (target p 0 s) ≤
      kept (ghost G S hh) q (some a) none (target p 0 s) D 0 +
        ENNReal.ofReal (C * ((s:ℝ)/t)^(B+8) * f * mean G (q ∘ some) P (box (3*s)) a /
          level betaChi s^2))
    (hpay : collect G S hh p a q s t n L
        (Stay.debit (ghost G S hh) q none D (some ∘ P) s t) ≤
      ENNReal.ofReal (C * ((s:ℝ)/t)^Volume.power * normal s t * Volume.unit t *
        ((box (3*s)).card * mean G (q ∘ some) P (box (3*s)) a))) :
    (reach (ghost G S hh) q (some a) none (target p 0 s)).toReal * level betaChi s^2 ≤
      ceiling c e ξ K C T L B s t * mean G (q ∘ some) P (box (3*s)) a * f := by
  obtain ⟨hl,hs⟩ := Jump.widths hw
  have hs' : 1 ≤ s := by omega
  have hL' : 1 ≤ L := by omega
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨Threshold.betaChi_pos,le_rfl⟩
  have hY : 0 ≤ ∑ v ∈ box (3*s), Bridge.response G (q ∘ some) a (P v) :=
    Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..
  have hM : 0 < ((box (3*s)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have hX : 0 ≤ mean G (q ∘ some) P (box (3*s)) a := div_nonneg hY hM.le
  have hu' := sq_pos_of_pos (level_pos hβ hs')
  by_cases hhalf : (reach (ghost G S hh) q (some a) none (target p 0 s)).toReal ≤
      2 * (kept (ghost G S hh) q (some a) none (target p 0 s) D 0).toReal
  · have hR := expense (hh := hh) G S p a hq hs' hn hL' t (box (3*s)) P
    obtain ⟨hI,hJ⟩ := collected G S hh P p a q ht (by omega) hL hl hc he hK hξ hu hy hq hv hv'
      hp hf ha hD h (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hR)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpay)
    have hA : p a ∉ box (2*s) := fun h' => ha (Critical.Cut.box_subset (by omega) h')
    have hS := supply (S := S) (hh := hh) hq hs' ht hn hL' hw hn' hA hedge hD hD' 0
    have hB := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) hS
    have hU := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hR
    have hV := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpay
    have h₁ : 0 ≤ penalty L := by unfold penalty; positivity
    have h₂ := (limit_pos hs' hn t).le
    have h₃ : 0 ≤ overhead s t n L := by unfold overhead; positivity
    have h₄ := normal_pos hs' t
    have h₅ := Volume.unit_pos ht
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₂,
      ENNReal.toReal_ofReal h₁] at hB
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal h₃,ENNReal.toReal_ofReal hY] at hU
    rw [ENNReal.toReal_ofReal (by positivity),mean,mul_div_cancel₀ _ hM.ne'] at hV
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hX) hp.le)
    exact normalized ht (by omega) hn'' hn'
      (terminalCost_pos hK (by positivity) he (by positivity)).le hC hT hp.le hY hu'.le
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hhalf hB hU hV hJ
  have hfinite := ne_top_of_le_ne_top (reach_finite _ hq)
    (kept_le (ghost G S hh) hq (some a) (b := none) (A := target p 0 s) (fun h => h) D 0)
  have hsmall := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hfinite,ENNReal.ofReal_ne_top⟩) hkeep
  rw [ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hsmall
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hp.le)
  rw [← le_div_iff₀ hu']
  refine le_trans ?_ (le_of_eq (show 2 * (C * ((s:ℝ)/t)^(B+8) * f *
    mean G (q ∘ some) P (box (3*s)) a / level betaChi s^2) = _ by ring))
  linarith only [hsmall,lt_of_not_ge hhalf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock
end
