module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Reflection.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection.Uniform

/-! An estimate on the reflected word has twice the number of
double marks and at most eight ordinary marks. Passing to the
square root preserves the price of the original exceptional pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection

open MeasureTheory NonGaussian
open NonGaussian.Dipole.Label (Far)
open NonGaussian.NearLeg.Label (rate)
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Relative.Weak (State)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Moment (leftWord)

private theorem mirror_price (F : Site → Site) (X Y T : List Site) (a d : Site)
    (b g : ℝ) {W : ℝ} (hw : 0 ≤ W) :
    b^((X ++ Y.map F).length + (Y ++ X.map F).length) *
      ((Real.sqrt W)^([a,d] ++ [a,d].map F).length * g^(T ++ T.map F).length) =
        (b^(X.length+Y.length) * (W * g^T.length))^2 := by
  have hh : (Real.sqrt W)^4 = W^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hw]
  have hx : (X ++ Y.map F).length + (Y ++ X.map F).length =
      (X.length+Y.length) + (X.length+Y.length) := by
    simp only [List.length_append,List.length_map]
    omega
  have ht : (T ++ T.map F).length = T.length + T.length := by
    simp only [List.length_append,List.length_map]
  rw [show ([a,d] ++ [a,d].map F).length = 4 from rfl,hh,hx,ht,pow_add b,pow_add g]
  ring

private theorem below_square {x y z C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) (hy : 0 ≤ y)
    (hx : x^2 ≤ C*z) (hz : z ≤ K*y^2) : x ≤ C*K*y := by
  have hh := one_le_mul_of_one_le_of_one_le hC hK
  have ht : C*K ≤ (C*K)^2 := by
    rw [sq]
    exact le_mul_of_one_le_left (zero_le_one.trans hh) hh
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans hh) hy)
  refine (hx.trans (mul_le_mul_of_nonneg_left hz (zero_le_one.trans hC))).trans ?_
  rw [← mul_assoc,mul_pow (C*K)]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

theorem doubled (m : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ k : ℕ, 72 ≤ k ∧ ∃ K ≥ (1:ℝ), ∀ {ν : Scaling.Collision.State}, Active ν →
      ∀ {t r s : ℕ} {B u : ℝ}, 0 < r → k*r ≤ s → 4*s ≤ t →
      amplitude ν (r/4) ≤ B → axial ν r ≤ u →
      ∀ {I E : Type} [Fintype I] [Fintype E] {G : NonGaussian.Bridge.Graph I E}
        {q : I → ℝ} {P : Site → I} {D : Finset Site}, Weak.Word.Copy ν G q P D (18*t) C →
      Doubled ν (State.ofGraph G q P) D m r s (9*B) u K := by
  obtain ⟨k,_,K,hK,hu⟩ := uniform (2*m) 8
  refine ⟨max 72 (k+2),le_max_left ..,C*K,one_le_mul_of_one_le_of_one_le hC hK,?_⟩
  intro ν hν t r s B u hr hs ht hb hg I E _ _ G q P D hcopy X Y U N T a d W
    h hp hm hn hbal hW hd hmem
  obtain ⟨F,hF,hfar,hpair,hword⟩ := hcopy
  have hs₀ : 72*r ≤ s := (Nat.mul_le_mul_right _ (le_max_left ..)).trans hs
  have hs₁ : (k+2)*r ≤ s := (Nat.mul_le_mul_right _ (le_max_right ..)).trans hs
  have hs₂ : ∀ x ∈ D, ∀ y ∈ D, Far s x (F y) :=
    fun x hx y hy => (hfar x hx y hy).mono (by omega)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mirror_layout hν hr hs₀ hF hs₂ hpair h hp (hg.trans hW) hd hmem
  have hlen := hp.length_eq
  simp only [List.length_append,List.length_cons] at hlen
  have hbound := hu hν hr hs₁ hb (hg.trans hW)
    (X ++ Y.map F) (Y ++ X.map F) (U ++ N.map F) (N ++ U.map F)
    (T ++ T.map F) ([a,d] ++ [a,d].map F)
    (by simp only [List.length_append,List.length_map]; omega)
    (by simp only [List.length_append,List.length_map]; omega)
    (by simp only [List.length_append,List.length_map]; omega) h₁ h₂ h₃ h₄ h₅
  have hw := (hν.axial_pos _).trans_le (hg.trans hW)
  rw [mirror_price F X Y T a d _ _ hw.le] at hbound
  have hb' := (hν.amplitude_pos _).trans_le hb
  have hg' := Return.Label.rate_pos hν r
  exact below_square hC hK (by positivity) (mirror_read hword hbal hmem) hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Reflection
end
