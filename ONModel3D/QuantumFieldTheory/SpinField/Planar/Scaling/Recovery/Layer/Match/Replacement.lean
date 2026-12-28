module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Coarse
import Mathlib.Tactic.Ring

/-! One shared amplitude for the entire family of local free
graphs. All marker assumptions concern the full state. The scale
factor in the coarse sum is allowed to vary over a bounded multiple
of the ratio of magnetic units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
local notation "Ω" => SpinConfiguration 2

theorem coarse_sub (o : Site) (l m : ℕ) (z : ℝ) (F G : Fin 2 → Ω → ℝ)
    (w : Site → ℝ) (j : Fin 2) (c : ℝ) (σ : Ω) :
    coarse o l m z (residual F G c) w j σ =
      coarse o l m z F w j σ - c * coarse o l m z G w j σ := by
  simp only [coarse,blend,place,residual,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {ν : State} {α C K A B a ε : ℝ}

theorem matched (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    (ha : 0 < a) (V : ℝ) (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∃ δ lo hi : ℝ, 0 < δ ∧ 0 < lo ∧ lo ≤ hi ∧
    ∀ W T ξ : ℝ, 0 ≤ T → 0 < ξ → ∀ᶠ m : ℕ in atTop,
      let b := width m
      ∀ {l : ℕ} {F : Fin 2 → Ω → ℝ} {u v : Site → ℝ},
      1 ≤ l → Profile ν l a V u → Profile ν l a V v →
      VectorTest (box l) F → (∀ j σ, |F j σ| ≤ 1) →
      (∫ σ, |F 0 σ - ε * Real.sin (t * magnetic (box l) v 0 σ)| ∂ν.toMeasure) ≤ δ →
      ∃ c ∈ Set.Icc lo hi, ∀ {z : ℝ} {π : State} {o : Site} {w : Site → ℝ},
        z^2 ≤ T * (axial ν l / axial ν (b*l)) →
        FreeExterior π (move o (box (3*b*l))) → (∀ i ∈ box m, |w i| ≤ W/(b:ℝ)^3) →
        ∀ j : Fin 2, (∫ σ, (coarse o l m z F w j σ -
          c * coarse o l m z (magnetic (box l) u) w j σ)^2 ∂π.toMeasure) ≤ ξ := by
  obtain ⟨t₀,h₀,hc⟩ := calibrated g (zero_lt_one.trans_le r.constant) ha V hε
  refine ⟨t₀,h₀,?_⟩
  intro t ht₀ ht₁
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,h⟩ := hc t ht₀ ht₁
  refine ⟨δ,lo,hi,hδ,hlo,hhi,?_⟩
  intro W T ξ hT hξ
  obtain ⟨N,_,hr⟩ := replacement r g ht W hi V hT hξ
  filter_upwards [hr] with m hm
  intro b l F u v hl hu hv hf hb he
  obtain ⟨hh,hs⟩ := wide hl hm.1
  have hv' := Nat.le_mul_of_pos_left l
    (Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.expansion_pos g.constant r.constant)
  have hd : l ≤ width m/N*l := by omega
  obtain ⟨hp,hm'⟩ := h hl hd hs (r.magnetic 0 l _ hl hd) hu hv hf (hb 0) he
  have hle := (abs_of_pos (hlo.trans_le hm'.1)).trans_le hm'.2
  refine ⟨_,hm',?_⟩
  intro z π o w hz hπ hw j
  simp_rw [← coarse_sub]
  exact hm.2.2 hl hu hf hb hp hle hz hπ hw j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
