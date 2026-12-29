module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

/-! Only a terminal volume test is needed for the adaptive choice.
All radii and the graph in the test come from the same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace


open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

open NonGaussian.Long.Cone.Order
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Current.Twist.Row.Aperture.Chosen (ends mark)
open Current.Twist.Row.Aperture.Chosen renaming volume → content
open Contact (unit clock region)
variable {u : ℕ → ℕ} {γ : ℕ → ℝ} {H : ℝ}

def Choice (b : ℕ → Length.Band) (V : Annulus) (u : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ᶠ N in atTop,
    ∀ B : (↥(box N) → ℝ) → Set ↥(box N), Seen B → Antitone B →
      (∀ s, ∀ x ∈ B s, x.val ∈ region V (u n)) →
      whole (b n) (u n) N (fun s => content (u n) (B s)) ≤ ENNReal.ofReal δ →
      ENNReal.ofReal (unit (XY.freeState (b n)) (u n)) *
        part (Clock.graph (b n) N) (ends (u n)) [mark V (u n)] (mark V (u n))
          (ends (u n)) B 1 ≤ ENNReal.ofReal (ε * clock (XY.freeState (b n)) (u n)^2)

theorem previous (hb : Bounds) (h : Plateau γ u H) (hH : 0 < H)
    {V : Annulus} (hc : Choice (row h) V u) : Prior (row h) V u := by
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := hc ε he
  obtain ⟨l,hl⟩ := (volume hb h hH V hδ).exists
  refine ⟨l,?_⟩
  filter_upwards [hd,hl] with n hn hn'
  filter_upwards [hn,hn',eventually_ge_atTop ((V.C+2)*2^(u n))] with N hN hN' hr
  rw [prior_eq _ _ hr]
  exact hN _ (tube_seen _ _ _) (tube_anti _ _ _) (fun _ _ hx => hx.1)
    (whole_tube (row h n) hr hδ.le hN')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
