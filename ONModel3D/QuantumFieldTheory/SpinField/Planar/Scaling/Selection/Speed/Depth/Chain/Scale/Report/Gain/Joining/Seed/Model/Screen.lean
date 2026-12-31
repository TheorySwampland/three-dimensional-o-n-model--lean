module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Face

/-! The energy and the long trial use the same field at every
location. The quantitative inputs are required only on fixed
finite sets, eventually in the original approximation filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {ι A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family ι A ν m}
    {l : Filter ι}

namespace Model

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ι} {v : Site} {R : ℕ}

open Angle (Chart)
open Real (exp)

structure Screen (l : Filter ι) (start j : ℕ) (H d : ℝ) : Prop where
  local_view : ∀ v r, ∀ᶠ i in l,
    Barrier (y.trial t i).μ.toMeasure (Seed.read (y.trial t i).report v (r+1))
      ((y.trial t i).law v (r+1)) drop ((y.trial t i).energy v r) (H*exp (-(d*r)))
  long_view : ∀ v ℓ, start ≤ ℓ → ∀ R, 2*64*ℓ^4 ≤ R → ∀ᶠ i in l,
    Chart.Screen (y.trial t i) v (8*R) (3*R+2*ℓ) ℓ (H*(1+(R:ℝ))^j*exp (-(d*ℓ)))
  long_pin : ∀ v ℓ, start ≤ ℓ → ∀ R, 2*64*ℓ^4 ≤ R → ∀ᶠ i in l,
    ∀ h : Extract.Plane (f.rows i) (y.P i) v (8*R),
      Shielded (y.P i) (y.field t h).joint.toMeasure (ℓ/4) (combine (3*R+2*ℓ) m)
        (H*(1+(R:ℝ))^j*exp (-(d*ℓ))/4)
  local_pin : ∀ v R, 2 ≤ R → ∀ᶠ i in l,
    ∀ h : Extract.Plane (f.rows i) (y.P i) v (8*R),
      Shielded (y.P i) (y.field t h).joint.toMeasure (R-1) (m+R) (H*exp (-(d*R))/4)

def Density (l : Filter ι) (C : ℝ) :=
  ∀ v R n, n+1 ≤ R → ∀ᶠ i in l, ∀ h : Extract.Plane (f.rows i) (y.P i) v R,
    Energy.Density ν (y.field t h).joint.toMeasure (y.L i) (m+n+1) (exp (Energy.volume n * C))

def Smooth (l : Filter ι) (B : ℕ → ℝ) :=
  ∀ᶠ i in l, 1 ≤ y.L i ∧ Tame ν.toMeasure B
    (fun σ => Carrier.reading (y.L i) σ - ∫ τ, Carrier.reading (y.L i) τ ∂ν.toMeasure)

theorem windows {start j : ℕ} {H d : ℝ}
    (hc : y.Covers l) (hs : 8 ≤ start) (h : y.Screen t l start j H d) :
    Windows l (y.trial t) start j (d/15) H := by
  intro v ℓ hℓ R hR
  have h₁ := hs.trans hℓ
  have h₂ : ℓ ≤ ℓ^4 := le_self_pow₀ (by omega) (by decide)
  have hroom := Tilt.Field.room m h₁ (show ℓ ≤ R by omega)
  filter_upwards [hc v (8*R),h.long_view v ℓ hℓ R hR,h.long_pin v ℓ hℓ R hR] with i hi hv hp
  have h₃ := hroom.full
  have he : Chart.errors j H (d/15) ℓ R = H*(1+(R:ℝ))^j*exp (-(d*ℓ)) := by
    unfold Chart.errors
    rw [mul_div_cancel₀ _ (by norm_num : (15:ℝ) ≠ 0)]
  refine ⟨y.L i,y.field t hi,y.realizes t hi (by omega) (by omega) (by omega),?_,?_⟩
  · rw [he]
    exact hp hi
  · rw [he]
    exact hv

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
