module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection.Words
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Reflection

/-! The reflected-copy comparison for a chosen set of weak
endpoints. One scale parameter handles all arrangements of the
prescribed number of marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open MeasureTheory NonGaussian
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Relative.Weak (State)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)

theorem reflection (m : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ k : ℕ, 72 ≤ k ∧ ∃ K ≥ (1:ℝ),
      ∀ {ν : Scaling.Collision.State}, Active ν →
      ∀ {t r s : ℕ} {B u : ℝ}, 0 < r → k*r ≤ s → 4*s ≤ t →
      amplitude ν (r/4) ≤ B → axial ν r ≤ u →
      ∀ {I E : Type} [Fintype I] [Fintype E] {G : NonGaussian.Bridge.Graph I E}
        {q : I → ℝ} {P : Site → I} {D : Finset Site},
      Weak.Word.Copy ν G q P D (18*t) C →
      Reflected ν (State.ofGraph G q P) D m s (9*B) u K := by
  obtain ⟨k,hk,K,hK,h⟩ := Reflection.doubled m hC
  refine ⟨k,hk,K,hK,?_⟩
  intro ν hν t r s B u hr hs ht hb hu I E _ _ G q P D hc
  exact Reflection.Doubled.words (h hν hr hs ht hb hu hc) hν hr
    ((Nat.mul_le_mul_right _ hk).trans hs) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
