module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Actual

/-! A disjoint pair of private reports realizes the finite conditional average without resampling the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}


open Reference Meet.Reading
open Chain.Scale.Report.Gain.Carrier (reader)
variable {A J : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype I] [Fintype J] {L : ℕ} {S : Finset Site}
    (P : Sensor A 0 L) (Q : Model (↥S → A))
    (hQ : ∀ x, Q.base x = entries ((reader P).draw ν) S x)
    {W : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {E F : Set Site} (hw : W.Uses E) (hv : V.Uses F) (hd : Disjoint E F)
    (hp : ∀ i, 0 < Q.charge W i)

include hQ hw hv hd hp in
theorem joint (v : I → ℝ) (i : J) :
    (∫ σ, W.obs P i σ * V.value P v σ ∂ν.toMeasure) =
      Q.charge W i * Q.average W V v i := by
  have h (σ : Ω) : W.obs P i σ * V.value P v σ =
      ∑ l, (W.join V).obs P (i,l) σ * v l := by
    simp only [Kernel.value,mul_sum,Kernel.obs_join P hw hv hd,mul_assoc]
  simp_rw [h]
  rw [integral_finsetSum _ (fun l _ => (((W.join V).obs_test P (i,l)).integrable _).mul_const _),
    Model.average,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_mul_const,Kernel.obs_charge _ P Q hQ,← mul_assoc,Model.conditional,
    mul_div_cancel₀ _ (hp i).ne']

include hQ hw hv hd hp in
theorem finite_compare {M : Observable} {S' T' : Set Site} {d : ℝ}
    (he : Transfer.Estimate ν (V.obs P) S' T' d)
    (hg : Test G C) (hc : 0 < C) (hs : DependsOn G S')
    (hl : ∀ f, DependsOn (W.value P f) T'ᶜ) (hm : Test M D) (hD : 0 < D) :
    ∑ i, Q.charge W i * |Q.average W V (forecast ν (V.obs P) M) i -
      forecast ν (W.obs P) G i| ≤ C*d + ∫ σ, |G σ - M σ| ∂ν.toMeasure :=
  compare (V.obs_test P) (V.obs_nonneg P) (V.obs_total P)
    (W.obs_test P) (W.obs_nonneg P) (W.obs_total P)
    he hg hc hs hl hm hD (W.obs_charge P Q hQ) (joint P Q hQ hw hv hd hp _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
