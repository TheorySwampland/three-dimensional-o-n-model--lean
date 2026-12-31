module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Weight

/-! Refinement on selected grids. Both cap and secant estimates
may now use the retained circle spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Select

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set
open Loop (patch latitude Weight)
open Loop.Time
open Refined.Dyadic (Decays Disks Secant integrated region)
open Loop.Ratio (radius)
open Physical (core hull)
open Reading (EndValue ExactAt Ordinary arcMean)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {F : ℝ → ℝ} {Δ T b : ℝ}
    {η t : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {n : ℕ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

def Caps (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Selected G (ξ T) t → Disks G (ξ T) t (capEnergy F Δ T)

def Base (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Selected G (ξ T) t → ∀ θ : ℝ, ∀ᵐ r : ℝ,
    (θ,r) ∈ patch → region G (ξ T) t (θ,r) (Physical.arc 0 0 (radius (θ,r))) = capEnergy F Δ T r

def Slopes (η : ℝ × ℝ → ℝ) (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Selected G (ξ T) t → Secant η G (ξ T) t (capEnergy F Δ T)

theorem refined (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hr : OnSource hν hS hp P (Reads η))
    (hd : OnSource hν hS hp P (fun G ξ _ _ => Decays G ξ))
    (ha : OnSource hν hS hp P Caps) (hb : OnSource hν hS hp P (Slopes η)) :
    OnSource hν hS hp P (Level.Refined η) := by
  apply Reading.through_end hν hS hp hw hs hr
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r h G K hD hY
  have hm := physical hν hS hp hd hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have he := ha hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hj := hb hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  filter_upwards [hm,he,hj] with T ht' ha' hb' f hf
  obtain ⟨t,hh,hm'⟩ := ht'
  exact integrated hw hs (continuous_capEnergy _ _ _) hm' (ha' t hh) (hb' t hh) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Select
