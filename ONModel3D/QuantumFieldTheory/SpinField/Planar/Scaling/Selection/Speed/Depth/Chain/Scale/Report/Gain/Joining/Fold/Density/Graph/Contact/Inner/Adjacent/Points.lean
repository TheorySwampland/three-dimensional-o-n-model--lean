module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Measured

/-! Test the same interior prediction against two independently placed magnetic points. Each exterior point uses its own annulus, and they need not be disjoint from one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner.Adjacent

set_option maxHeartbeats 1800000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

open Filter Finset Real TreeJet WordJet
open Density.Paired
open scoped Classical Topology

open Fold.Density

variable {A I J J' : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype J']
    {S : Finset Site} {D E E' : Set Site}
    {Q : Model (↥S → A)} {P : Kernel (↥S → A) I}
    {T : Kernel (↥S → A) J} {T' : Kernel (↥S → A) J'}
    {a : J → Direction} {b : J' → Direction}
    {k : ℕ} {r H Y η : ℝ} {f g : I → Direction}
    {O R F G : (↥S → A) → Direction}

theorem points (hp : Prediction Q k r D P F f H η)
    (hq : Prediction Q k r D P G g H η)
    (hl : Prediction Q k r E T O a H η) (hr : Prediction Q k r E' T' R b H η)
    (hd : Disjoint E D) (hd' : Disjoint E' D)
    (hc : Q.Faithful (T.join P) k r 1 η)
    (hc' : Q.Faithful (T'.join P) k r 1 η)
    (hH : 1 ≤ H) (hη : η ≤ 1) (hy : 1 ≤ Y)
    (hu : ∀ i, testNorm k r (a i) ≤ Y) (hv : ∀ i, testNorm k r (b i) ≤ Y) :
    Tested k r H Y Y η (Q.law (O*F)) (Q.law (O*G))
      (Q.law (R*F)) (Q.law (R*G)) (Wedge.area Q P k r f g) := by
  have h₀ := zero_le_one.trans hH
  have h₁ := zero_le_one.trans hy
  have hL := Pairing.controlled hc zero_le_one h₁ hu
  have hR := Pairing.controlled hc' zero_le_one h₁ hv
  have he := hp.link.nonneg
  have hf := Paired.point hp hl hd hy
  have hg := Paired.point hq hl hd hy
  have hf' := Paired.point hp hr hd' hy
  have hg' := Paired.point hq hr hd' hy
  refine ⟨detector_sum h₀ h₁ hη hf (hL.bound h₁ zero_le_one h₀ hp.bound),
    detector_sum h₀ h₁ hη hg (hL.bound h₁ zero_le_one h₀ hq.bound),
    detector_sum h₀ h₁ hη hf' (hR.bound h₁ zero_le_one h₀ hp.bound),
    detector_sum h₀ h₁ hη hg' (hR.bound h₁ zero_le_one h₀ hq.bound),?_⟩
  refine (hL.change hR h₁ h₁ zero_le_one he h₀ h₀ hp.bound hq.bound
    hf hg hf' hg').trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg h₁ h₁))
  rw [add_assoc,show ((1:ℝ)+1)^2=4 by norm_num]
  exact add_le_add le_rfl (error_bound h₀ he hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inner.Adjacent
end
