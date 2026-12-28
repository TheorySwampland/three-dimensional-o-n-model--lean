module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Stair

/-! A deterministic contraction of the normalized magnetic means
transfers to the actual conditional letter laws. The allowed
additive error can be taken to zero along any visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open MeasureTheory Filter Critical Layer.Match
open Layer.Band.Tree (one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] {Δ t : ℝ}
    {R : Tag.Vector I → Law A}

def vector (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ)
    {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L) :=
  average 0 L m (Tag.average P) z (Stair.coefficient m (Tag.menu ψ f) g)
    (Stair.color J Prod.snd)

def idealGap (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    {L : ℕ} (P Q : Sensor (A × Tag.Bits) 0 L) (i : Site) (σ : Ω) :=
  let T := Normalize.table J t (Tag.channel e R freq)
  Draw.variation (T (vector ψ f g m z P i σ)) (T (vector ψ f g m z Q i σ))

theorem tagged (hΔ : Δ < 3/4) (hR : ∀ a x, AnalyticAt ℝ (fun u => (R u).mass a) x)
    (e : Tag.Gain) (freq : ℝ) (ht : 0 < t)
    (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
    ∀ {ν : ProbabilityMeasure Ω} {l : ℕ} {P Q : Sensor (A × Tag.Bits) 0 l} {d : ℝ},
      Tag.Aligned l P.read → Tag.Aligned l Q.read →
      (∀ i, (∫ σ, (P.distance Q i σ)^2 ∂ν.toMeasure) ≤ d^2) →
      ∀ i : Site, let K := Tag.update ψ f R e freq g m z t
      (∫ σ, ((one P m K).output.distance (one Q m K).output i σ)^2 ∂ν.toMeasure) ≤
        2 * (∫ σ, (idealGap ψ f R e freq g m z t P Q i σ)^2 ∂ν.toMeasure) + η * d^2 := by
  have hc (a) : ContDiff ℝ 2 (fun x => (Tag.channel e R freq x).mass a) :=
    AnalyticOnNhd.contDiff (fun x _ => Tag.channel_analytic e R freq hR a x)
  filter_upwards [fixed hΔ hc ht (Tag.menu ψ f) Prod.snd g hη] with m hm
  intro z ν l P Q d hp hq hd i
  exact hm hp.vector.continuous hq.vector.continuous hp.marker hq.marker hd i

theorem contract (hΔ : Δ < 3/4) (hR : ∀ a x, AnalyticAt ℝ (fun u => (R u).mass a) x)
    (e : Tag.Gain) (freq : ℝ) (ht : 0 < t)
    (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
    ∀ {ν : ProbabilityMeasure Ω} {l : ℕ} {P Q : Sensor (A × Tag.Bits) 0 l} {d ε : ℝ},
      Tag.Aligned l P.read → Tag.Aligned l Q.read →
      (∀ i, (∫ σ, (P.distance Q i σ)^2 ∂ν.toMeasure) ≤ d^2) →
      ∀ i : Site, let K := Tag.update ψ f R e freq g m z t
      (∫ σ, (idealGap ψ f R e freq g m z t P Q i σ)^2 ∂ν.toMeasure) ≤ d^2/16 + ε →
      (∫ σ, ((one P m K).output.distance (one Q m K).output i σ)^2 ∂ν.toMeasure) ≤
        d^2/4 + 2*ε := by
  filter_upwards [tagged hΔ hR e freq ht ψ f g (by norm_num : (0:ℝ) < 1/8)] with m hm
  intro z ν l P Q d ε hp hq hd i K hg
  refine (hm hp hq hd i).trans ?_
  change 2 * (∫ σ, (idealGap ψ f R e freq g m z t P Q i σ)^2 ∂ν.toMeasure) +
    1/8*d^2 ≤ d^2/4 + 2*ε
  linarith only [hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
