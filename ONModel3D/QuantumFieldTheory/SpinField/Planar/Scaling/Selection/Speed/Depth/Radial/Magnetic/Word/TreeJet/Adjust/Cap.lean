module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Tariff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix both cutoff heights and their common decay before choosing the frame or Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology



open Critical MeasureTheory NonGaussian Reference Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing (mean)
open Survey (panel shell thickness)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {G m : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {ψ : RealTest} {e : Tag.Gain} {freq τ C₀ D c₀ c : ℝ}

structure Cap (hν : IsFreeBoundaryState betaChi ν)
    (K : Channel (width m) (A × Tag.Bits)) (G : ℕ) (ψ : RealTest) (e : Tag.Gain)
    (freq τ C₀ D c₀ c : ℝ) : Prop where
  one : 1 ≤ C₀
  height : C₀ ≤ D
  positive : 0 < c₀
  rate : 0 < c
  small : c < Leaf.charge c₀
  paid : ∃ d : ℕ, ∀ᶠ j : ℕ in atTop,
    ∀ {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L), d ≤ L → Chain.Admissible ν ψ e freq τ P →
      (∀ {w}, Contact.Parcel m G 0 j K w → ∀ ζ : ℝ, 0 < ζ →
        let T := panel K (shell m G (thickness 4 j)) (fun i a => ζ * Tag.mark i a) w
        let q := mean ((reader P).draw ν) T.sites
        ∀ i ∈ T.legs,
          (∑ a ∈ T.atoms, q (T.joint a) * (if C₀ < |T.score q a i| then 1 else 0)) ≤ exp (-c₀*j)) ∧
      (∃ E b, E ≤ D ∧ E * exp (-b*j) ≤ exp (-c*j) ∧
        ∀ {w}, Contact.Parcel m G 0 j K w → Thick.Price hν K P G j w E b)

theorem cap (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hm : 1 < width m) (hg : 8 ≤ G) (hf : Magnet.Correct ν ψ e freq τ) :
    ∃ C₀ D c₀ c, Cap hν K G ψ e freq τ C₀ D c₀ c := by
  obtain ⟨a,_,C,hC,c₀,hc₀,ha⟩ := Overflow.window hν hc hm hg hf
  obtain ⟨b,_,D,_,c,hc',hb⟩ := Thick.tariff hν hm hg hf K
  let r := min (Leaf.charge c₀) c / 2
  have hr := lt_min (Leaf.charge_pos hc₀) hc'
  have h₁ : r < Leaf.charge c₀ := (half_lt_self hr).trans_le (min_le_left ..)
  have h₂ : r < c := (half_lt_self hr).trans_le (min_le_right ..)
  refine ⟨C,max C D,c₀,r,hC,le_max_left ..,hc₀,half_pos hr,h₁,max a b,?_⟩
  filter_upwards [ha,hb,save h₂ D] with j hj hk ht L P hL hp
  exact ⟨hj P ((le_max_left ..).trans hL) hp,D,c,le_max_right ..,ht,
    hk P ((le_max_right ..).trans hL) hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
