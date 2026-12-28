module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Collect

/-! The time comparison at the ordinary first entrances. The same
cutoff governs the restored field suffix and the ordinary time.
Cauchy–Schwarz is applied to the actual prefix law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

open MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (ghost erase erase_nonneg level level_pos reach_finite target)
open Scaling.Thermal.Length.Weak.Choose
open Label.Diagonal (Local terminalCost terminalCost_pos)
open Jump (tile mean)
open Current.Field.Time
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)
    (P : Site → I) (p : I → Site) (a : I) (q : Option I → ℝ)
    {D : (Option I → ℝ) → ℝ} {c d e ξ K T f : ℝ} {s t n L : ℕ}

def Tested (c d e K T f : ℝ) (s t L : ℕ) (D : (Option I → ℝ) → ℝ) : Prop :=
  ∀ z ∈ box (2*s), ∀ y r,
    At (ghost G S hh) (erase*q) none (target p z (L*t)) (some y) r →
    D (Function.update r none (q none)) ≤ 0 →
      Jump.Traits G P (r ∘ some) betaChi c d (tile t z) s t y ∧
      Local G (r ∘ some) (tile t z) P (tile (2*t) z) K (e * level betaChi t ^ 2)
        (Qualification.amplitude (XY.freeState betaChi) t) ∧
      Source.Field G (r ∘ some) y S (fun i => p i-z ∈ box t)
        (fun i => p i-z ∈ box (3*t)) (level betaChi t)
        (T * mean G (r ∘ some) P (tile t z) y) ∧
      ∀ i, p i-z ∈ box (3*t) →
        Bridge.response (ghost G S hh) (Source.table (r ∘ some) (q none)) (some i) none ≤ f

theorem collected (ht : 1 ≤ t) (hs : t ≤ s) (hL : 6 ≤ L) (hl : L*t ≤ s)
    (hc : 0 < c) (he : 0 < e) (hK : 1 ≤ K) (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hn : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X betaChi t ≤ c/8 * X betaChi s)
    (hq : 0 ≤ q) (hv : 0 < q none) (hv' : q none ≤ 1) (hp : 0 < f)
    (hf : f ≤ level betaChi t * Real.sqrt (q none)) (ha : p a ∉ box (3*s))
    (hD : Measurable D) (h : Tested G S hh P p q c d e K T f s t L D)
    (hr : usage G S hh p a q s t n L (box (3*s)) P ≠ ⊤)
    (hZ : collect G S hh p a q s t n L
      (Stay.debit (ghost G S hh) q none D (some ∘ P) s t) ≠ ⊤) :
    income G S hh p a q s t n L D 0 ≠ ⊤ ∧
      ((income G S hh p a q s t n L D 0).toReal * (level betaChi s^2 * (box (3*s)).card))^2 ≤
      terminalCost K (2/ξ) e (c/1372) * (T*f)^2 / Volume.unit t *
        (usage G S hh p a q s t n L (box (3*s)) P).toReal *
        (collect G S hh p a q s t n L (Stay.debit (ghost G S hh) q none D (some ∘ P) s t)).toReal := by
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨Threshold.betaChi_pos,le_rfl⟩
  have hc' : 0 < ((box (3*s)).card:ℝ) := by rw [Pressure.box_card]; positivity
  have hu' := Volume.unit_pos ht
  have h₀ := terminalCost_pos hK (by positivity : 0 < 2/ξ) he (by positivity : 0 < c/1372)
  unfold usage collect at hr
  unfold collect at hZ
  refine Jump.draw_balance (mul_nonneg erase_nonneg hq) (Jump.outside p a ha hl)
    (mul_pos (sq_pos_of_pos (level_pos hβ (ht.trans hs))) hc') (by positivity)
    (suffix_measurable _ _ _ _ _ _ hD) (row_measurable _ _ _)
    (Stay.debit_measurable _ _ _ hD _ _ _) hr hZ ?_
  rintro z hz (_|y) r ha'
  · exact False.elim ha'.entered.inside
  have hq' := ha'.entered.nonnegative
  have hr' : r none = 0 := by rw [ha'.clean]; simp [erase]
  have hR : ∀ i ∈ box (3*s),
      0 ≤ Bridge.response (ghost G S hh) r (some y) ((some ∘ P) i) := fun _ _ =>
    Bridge.response_nonneg ..
  dsimp only [suffix]
  rw [Stay.debit_eq _ _ _ _ _ _ _ _ _ hq',Scaling.Thermal.Length.Weak.Choose.row,← ENNReal.ofReal_sum_of_nonneg hR]
  by_cases hd : D (Function.update r none (q none)) ≤ 0
  · rw [ite_eq_left hd,ite_eq_left hd,Jump.restore_table,Jump.physical_target]
    refine ⟨reach_finite _ (Source.table_nonneg (fun i => hq' (some i)) hv.le),
      ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top,?_⟩
    have hz' : 0 ≤ Volume.total (ghost G S hh) (box (3*s)) (some ∘ P)
        (some y) r (tile t z) :=
      Finset.sum_nonneg fun _ _ => Stay.see_nonneg _ _ _ hq' fun _ _ hle =>
        Stay.clock_nonneg _ _ hle
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg hR),ENNReal.toReal_ofReal hz',
      erase_total S hh hr']
    simp only [Function.comp_apply,Jump.erase_response G S hh hr']
    obtain ⟨hm,hlocal,hfield,hcap⟩ := h z hz y r ha' hd
    exact terminal ht hs hL hc he hξ hu hn hz (fun i => hq' (some i)) hm hlocal
      ENNReal.toReal_nonneg (hfield _ hh _ hv hv' _ hp hf hcap)
  simp [hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock
end
