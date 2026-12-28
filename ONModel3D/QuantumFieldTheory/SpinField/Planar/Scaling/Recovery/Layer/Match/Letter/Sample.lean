module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Absolute

/-! Transfer from full-state agreement of the fine readout to
absolute mean error for actual words, uniformly in the sampling
site, weights and choice of free exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open MeasureTheory StatisticalMechanics Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open NonGaussian.Threshold (axial)
open Band.Tree (combine grouped)
open Letter (Sensor)
local notation "Ω" => SpinConfiguration 2

def target (o : Site) (l m : ℕ) (u : Site → ℝ) (z : ℝ)
    (w : Site → ℝ) (j : Fin 2) (i : Site) :=
  coarse (center o (combine m l) i) l m z (magnetic (box l) u) w j

theorem continuous_target (o : Site) (l m : ℕ) (u : Site → ℝ) (z : ℝ)
    (w : Site → ℝ) (j : Fin 2) (i : Site) :
    Continuous (target o l m u z w j i) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_const.mul
    (((VectorTest.magnetic _ _).continuous j).comp (continuous_shift _)))

variable {ν : State} {α C K A B a ε : ℝ}

theorem sampled (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (ha : 0 < a) (V : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∃ δ lo hi : ℝ, 0 < δ ∧ 0 < lo ∧ lo ≤ hi ∧
    ∀ W T ξ : ℝ, 0 ≤ T → 0 < ξ → ∀ᶠ m : ℕ in atTop,
      let b := width m
      ∀ {l : ℕ} {F : Fin 2 → Ω → ℝ} {u v : Site → ℝ} {o : Site}
        {D : Type} [Fintype D] {S : Sensor D o l} {H : Fin 2 → D → ℝ},
      1 ≤ l → Profile ν l a V u → Profile ν l a V v →
      VectorTest (box l) F → Marker S H F →
      (∫ σ, |F 0 σ - ε * Real.sin (t * magnetic (box l) v 0 σ)| ∂ν.toMeasure) ≤ δ →
      ∃ c ∈ Set.Icc lo hi, ∀ {z : ℝ} {π : State} {i : Site} {w : Site → ℝ},
        z^2 ≤ T * (axial ν l / axial ν (b*l)) →
        FreeExterior π (move (center o (combine m l) i) (box (3*b*l))) →
        (∀ d ∈ box m, |w d| ≤ W/(b:ℝ)^3) →
        ∀ j : Fin 2, (∫ σ, error (grouped S m) i (reading m H z w j)
          (fun τ => c * target o l m u z w j i τ) σ ∂π.toMeasure) ≤ ξ := by
  obtain ⟨t₀,h₀,hc⟩ := matched r g ht ha V hε
  refine ⟨t₀,h₀,?_⟩
  intro t ht₀ ht₁
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,h⟩ := hc t ht₀ ht₁
  refine ⟨δ,lo,hi,hδ,hlo,hhi,?_⟩
  intro W T ξ hT hξ
  filter_upwards [h W T (ξ^2/4) hT (by positivity),
    eventually_cost g W hT (show 0 < ξ^2/2 by positivity)] with m hm hn
  intro b l F u v o D _ S H hl hu hv hf hs he
  obtain ⟨c,hc,hm'⟩ := hm hl hu hv hf hs.bound he
  refine ⟨c,hc,?_⟩
  intro z π i w hz hπ hw j
  exact hs.absolute hξ hf.continuous
    (continuous_const.mul (continuous_target o l m u z w j i))
    (hn hl hz hw) (hm' hz hπ hw j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
