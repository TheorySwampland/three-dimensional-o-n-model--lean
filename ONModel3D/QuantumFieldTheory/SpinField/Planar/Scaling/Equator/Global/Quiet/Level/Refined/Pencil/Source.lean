module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Physical

/-! One countable auxiliary registration suffices for all chord widths used in the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric MeasureTheory Filter
open Latitude (widths belt)
open Loop (patch)
open Bow (Listed Requires)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Pointwise ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {t : ℝ × ℝ → ℝ} {a r C l θ : ℝ} {n : ℕ}

theorem registration : Requires (fun t => ∀ d : ℚ, Registered t d) :=
  Requires.all fun d => requires d

theorem available (hg : Shapes) (hv : VacuumPrice G)
    (h : ∀ z ∈ patch, Dyadic.Decay (Table.net G z) x G.vacuum)
    (hs : ∀ t, Dyadic.Choices G x t → Slice.Separated G x t)
    (he : ∀ t, Cap.Select.Selected G x t → Terminal.Estimate (Slice.entropy G x t) t) :
    Rates G x := by
  obtain ⟨Y,hy,hY⟩ := registration
  obtain ⟨t,ht⟩ := Terminal.chosen h hy
  exact rates hg hv (hs t ht.1.1) (he t ht.1) (hY t ht.2)

open Critical Critical.Interaction NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hg : Shapes) (hv : OnSource hν hS hp P (fun G _ _ _ => VacuumPrice G))
    (hd : OnSource hν hS hp P (fun G ξ _ _ => Dyadic.Decays G ξ))
    (he : OnSource hν hS hp P (fun G ξ _ _ => Terminal.Target G ξ)) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, Rates G (ξ T)) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r ha G K hD hY
  have ho := hv hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY
  have h₁ := hd hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY
  have h₂ := he hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY
  have h₃ := Slice.physical hν hS hp hd hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ y X r K hD hY
  filter_upwards [h₁,h₂,h₃] with T h₄ h₅ h₆
  exact available hg ho h₄ h₆ fun t ht => (h₅ t ht).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
