module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Trace

/-! Estimate one changed leg at a time only after projecting every other leg. The bound is uniform over all remaining labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

variable {I : Type} {s a : Finset I} {i : I} {f g : I → Observable}

variable {z : I → Site} {l : I → ℕ}


theorem rest_le (hD : 1 ≤ D) (hf : ∀ i σ, |f i σ| ≤ D)
    (hg : ∀ i σ, |g i σ| ≤ D) (σ : Ω) :
    |rest s a i f g σ| ≤ D^s.card := by
  rw [rest,Meet.Marker.word,abs_prod]
  refine (prod_le_prod₀ (g := fun _ => D) (fun _ _ => abs_nonneg _) (fun j _ => ?_)).trans ?_
  · rw [mix]
    split
    · exact hf j σ
    exact hg j σ
  rw [prod_const]
  exact pow_le_pow_right₀ hD (card_le_card (erase_subset ..))

theorem change (hf : IsBoundedObservable X) (hg : IsBoundedObservable Y)
    (hu : IsBoundedObservable H) (hk : ∀ σ, |H σ| ≤ K)
    (he : (∫ σ, |X σ - Y σ| ∂μ.toMeasure) ≤ η) :
    |(∫ σ, X σ * H σ ∂μ.toMeasure) - (∫ σ, Y σ * H σ ∂μ.toMeasure)| ≤ η*K := by
  have hi := (hf.sub hg).integrable μ
  have hK := (abs_nonneg _).trans (hk (exterior 0))
  rw [← integral_sub ((hf.mul hu).integrable μ) ((hg.mul hu).integrable μ)]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (mul_le_mul_of_nonneg_right he hK))
  rw [← integral_mul_const]
  refine integral_mono (Integrable.abs (((hf.mul hu).integrable μ).sub
    ((hg.mul hu).integrable μ))) (hi.abs.mul_const K) fun σ => ?_
  dsimp only
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hk σ) (abs_nonneg _)

theorem Ready.compare (h : Ready μ z l H) (hf : Factors l f) (hg : Factors l g)
    (s : Finset I) (hD : 1 ≤ D) (hK : ∀ σ, |H σ| ≤ K)
    (ha : ∀ i σ, |projected z l f i σ| ≤ D) (hb : ∀ i σ, |projected z l g i σ| ≤ D)
    (he : ∀ i, (∫ σ, |projected z l f i σ - projected z l g i σ| ∂μ.toMeasure) ≤ η) :
    |(∫ σ, word s (localize z f) σ * H σ ∂μ.toMeasure) -
      (∫ σ, word s (localize z g) σ * H σ ∂μ.toMeasure)| ≤
        s.card * (η * (D^s.card * K)) := by
  rw [h.project hf s,h.project hg s]
  apply telescope
  intro a _ i _ _
  have hx : ∀ i, IsBoundedObservable (projected z l f i) := (hf.project h.positive).local_bounded z
  have hy : ∀ i, IsBoundedObservable (projected z l g i) := (hg.project h.positive).local_bounded z
  refine change (hx i) (hy i) ((rest_bounded hx hy).mul h.bounded) ?_ (he i)
  intro σ
  rw [abs_mul]
  exact mul_le_mul (rest_le hD ha hb σ) (hK σ) (abs_nonneg _) (pow_nonneg (zero_le_one.trans hD) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
