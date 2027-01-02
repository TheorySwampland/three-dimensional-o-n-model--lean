module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Transfer

/-! Pair the antisymmetric product at the physical terminal ring. The untouched marks and the predicted reference are kept in their own exterior spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset TreeJet WordJet
open Pairing (reading Controlled)
open scoped Classical

variable {X I J J' : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype J']
    {S : Finset Site} {D E : Set Site}
    {Q : Model (↥S → X)} {P : Kernel (↥S → X) I}
    {T : Kernel (↥S → X) J} {T' : Kernel (↥S → X) J'}
    {a : J → Direction} {b : J' → Direction}
    {k : ℕ} {r H A Y η : ℝ} {f g : I → Direction}
    {O R F G : (↥S → X) → Direction}

theorem measured (hp : Prediction Q k r D P F f H η)
    (hq : Prediction Q k r D P G g H η) (hr : Prediction Q k r E T' R b H η)
    (hd : Disjoint E D) (hl : Located T Dᶜ)
    (hc : Q.Faithful (T.join P) k r 1 η)
    (hc' : Q.Faithful (T'.join P) k r 1 η)
    (hH : 1 ≤ H) (hη : η ≤ 1) (ha : 0 ≤ A) (hy : 1 ≤ Y)
    (hu : ∀ i, testNorm k r (a i) ≤ A) (hv : ∀ i, testNorm k r (b i) ≤ Y)
    (hF : testNorm k r (Q.law (O*F) - Q.law (report T a*F)) ≤ A*H*η)
    (hG : testNorm k r (Q.law (O*G) - Q.law (report T a*G)) ≤ A*H*η) :
    Tested k r H A Y η (Q.law (O*F)) (Q.law (O*G))
      (Q.law (R*F)) (Q.law (R*G)) (Wedge.area Q P k r f g) := by
  have h₀ := zero_le_one.trans hH
  have h₁ := zero_le_one.trans hy
  have hL := Pairing.controlled hc zero_le_one ha hu
  have hR := Pairing.controlled hc' zero_le_one h₁ hv
  have he := hp.link.nonneg
  have hf := clipped hp hl ha hu hH hF
  have hg := clipped hq hl ha hu hH hG
  have hf' := point hp hr hd hy
  have hg' := point hq hr hd hy
  refine ⟨detector_sum h₀ ha hη hf (hL.bound ha zero_le_one h₀ hp.bound),
    detector_sum h₀ ha hη hg (hL.bound ha zero_le_one h₀ hq.bound),
    detector_sum h₀ h₁ hη hf' (hR.bound h₁ zero_le_one h₀ hp.bound),
    detector_sum h₀ h₁ hη hg' (hR.bound h₁ zero_le_one h₀ hq.bound),?_⟩
  refine (hL.change hR ha h₁ zero_le_one he h₀ h₀ hp.bound hq.bound
    hf hg hf' hg').trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha h₁))
  rw [add_assoc,show ((1:ℝ)+1)^2=4 by norm_num]
  exact add_le_add le_rfl (error_bound h₀ he hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
