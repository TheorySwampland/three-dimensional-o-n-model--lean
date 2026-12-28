module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase.Volume

/-! The exit law is dominated by the original bridge in every
continuous terminal test. The resulting estimate still allows
the whole choice of tiles to depend on the observed prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian
open Prefix (law Point Plan)
open Twist.Row.Jump (normal normal_pos factor factor_ge)
open Scaling.Thermal.Length.Weak (erase erase_nonneg ghost)
open Scaling.Thermal.Length.Weak.Choose (admitted)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} (a : I) (B : Plan I)

theorem dominated (hq : 0 ≤ q) :
    Volume.Dominated G q a (law G a q B) Point.vertex Point.table := by
  refine ⟨?_,Prefix.table_measurable,Prefix.law_inside G a B hq,?_⟩
  · intro i u y
    exact MeasurableSet.const (y = i)
  intro b F hf hn
  rw [read G a b hq hf hn]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (Prefix.law_bound G a B hq b hf.measurable.ennreal_ofReal)
  filter_upwards [Prefix.law_inside G a B hq] with x hx
  exact read G _ _ hx.1 hf fun r hr he => hn r hr (he.trans hx.2)

variable {s t n L : ℕ}

def later (P : Site → I) (s t : ℕ) (Z : Finset Site) (a : I) (r : I → ℝ) :=
  ENNReal.ofReal (normal s t) * receipt G (box (3*s)) P (share s t Z) a r

theorem later_measurable (P : Site → I) (s t : ℕ) (Z : Finset Site) :
    Measurable (later G P s t Z a) :=
  (measurable_receipt G _ _ _ _).const_mul _

theorem later_integral (hq : 0 ≤ q) (P : Site → I) (s t : ℕ) (Z : List I → Finset Site) :
    (∫⁻ x : Point I, later G P s t (Z x.word) x.vertex x.table ∂law G a q B) =
      ENNReal.ofReal (normal s t) * ∫⁻ x : Point I, ENNReal.ofReal
        (Volume.future G (box (3*s)) P x.vertex x.table (share s t (Z x.word))) ∂law G a q B := by
  have hm : Measurable (fun x : Point I =>
      receipt G (box (3*s)) P (share s t (Z x.word)) x.vertex x.table) :=
    Prefix.measurable_point (f := fun x : Point I =>
      receipt G (box (3*s)) P (share s t (Z x.word)) x.vertex x.table)
        (fun u b => measurable_receipt G (box (3*s)) P (share s t (Z u)) b)
  unfold later
  rw [lintegral_const_mul _ hm]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [Prefix.law_inside G a B hq] with x hx
  exact receipt_eq G _ _ _ _ hx.1

open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Twist.Row.Region (graph place)

theorem after {P : Side} {o y : Cube P} {S : Finset (Cube P)} {Q : Option (Cube P) → ℝ}
    {h : ℝ} {hh : 0 ≤ h} {U C : ℝ} {d : ℕ}
    (p : Cube P → Site) (B : Plan (Option (Cube P))) (hq : 0 ≤ Q)
    (ht : 1 ≤ t) (hs : 7*t ≤ s) (hn : 1 ≤ n) (hL : 1 ≤ L) (hu : n*(8*t) ≤ s)
    (hU : 343 * factor L ≤ U) (he : Volume.Estimate C U d s t o (Q ∘ some) y) :
    let W := ghost (graph P) S hh
    (∫⁻ x : Point (Option (Cube P)), later W (some ∘ place o) s t (admitted p s t n L x.word)
      x.vertex x.table ∂law W (some y) (erase*Q) B) ≤
    ENNReal.ofReal (normal s t) * ENNReal.ofReal
      (C * ((s:ℝ)/t)^Volume.power * Volume.unit t *
        ((box (3*s)).card * Twist.Row.Jump.mean (graph P) (Q ∘ some) (place o) (box (3*s)) y)) := by
  intro W
  have h₀ := mul_nonneg erase_nonneg hq
  have h₁ := dominated W (some y) B h₀
  let Z := admitted p s t n L
  let w (x : Point (Option (Cube P))) := share s t (Z x.word)
  rw [later_integral W (some y) B h₀ _ s t Z,Erase.future h₁]
  refine mul_le_mul_right (he.after _ _ _ w (Erase.dominated h₁) ?_) _
  refine Filter.Eventually.of_forall fun x => ⟨fun i _ => ?_,?_⟩
  · exact ⟨share_nonneg (by omega) _ _ _, (share_le (by omega) _ _ _).trans
      (le_trans (by linarith only [factor_ge L]) hU)⟩
  exact (share_bound p ht hs hn hL hu x.word).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (by positivity)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
