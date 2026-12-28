module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Residual

/-! Coarse magnetic replacement in each sufficiently large free
region, with the coefficient computed once at the origin. The bound
holds for any weighted reading of that same set of fine cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
local notation "Ω" => SpinConfiguration 2

def coarse (o : Site) (l m : ℕ) (z : ℝ) (F : Fin 2 → Ω → ℝ) (w : Site → ℝ)
    (j : Fin 2) (σ : Ω) :=
  blend (box m) w (fun i => place (center o l i) z F j) σ

variable {ν : State} {α C K A B T R a ε : ℝ}

theorem replacement (r : Rates ν K A B) (g : Growth ν α C)
    (ht : Current.BoundedTwist) (W R V : ℝ) (hT : 0 ≤ T) (he : 0 < ε) :
    ∃ N : ℕ, 128 < N ∧ ∀ᶠ m : ℕ in atTop,
      let b := width m
      let t := b/N
      threshold C K ≤ t ∧ t ≤ b ∧
      ∀ {l : ℕ} {F : Fin 2 → Ω → ℝ} {u : Site → ℝ} {a : ℝ},
        let U := magnetic (box l) u
        let D := box (t*l)
        let c := ratio betaChi D F U
        1 ≤ l → Profile ν l a V u → VectorTest (box l) F → (∀ j σ, |F j σ| ≤ 1) →
        0 < response betaChi D U → |c| ≤ R →
        ∀ {z : ℝ} {π : State} {o : Site} {w : Site → ℝ},
          z^2 ≤ T * (axial ν l / axial ν (b*l)) →
          FreeExterior π (move o (box (3*b*l))) → (∀ i ∈ box m, |w i| ≤ W/(b:ℝ)^3) →
          ∀ j : Fin 2, (∫ σ, coarse o l m z (residual F U c) w j σ ^ 2 ∂π.toMeasure) ≤ ε := by
  obtain ⟨M,hm,hd⟩ := local_domination ht
  have hp := g.constant_pos
  have hk := zero_le_one.trans r.constant
  have ha := r.even.nonneg.1
  have hb := r.even.nonneg.2
  have h₀ := zero_le_one.trans hm
  have h₁ : 0 ≤ M*(A*C^3) := by positivity
  have h₂ : 0 ≤ M*predictionFactor C B K (expansion C K) := by unfold predictionFactor; positivity
  have h₃ : 0 ≤ allowance T C R V := by unfold allowance; positivity
  obtain ⟨q,N,hq,hN,h⟩ := sum_of_rates g hk h₁ h₂ h₃ he W (threshold C K) 128
  refine ⟨N,hN,?_⟩
  filter_upwards [h] with m hm'
  refine ⟨hq.le.trans hm'.1,hm'.2.1,?_⟩
  intro l F u a' U D c hl hu hf hF hpos hc z π o w hz hπ hw j
  have he' := (wide hl (hq.le.trans hm'.1)).1
  have h₄ := Nat.le_mul_of_pos_left l (expansion_pos g.constant r.constant)
  have hD : box l ⊆ D := Critical.Cut.box_subset (by omega)
  have hν := (Scaling.Equator.Window.Ramp.Budget.Trial.Relay.FreeReference.full g.free D).inside _ hD
  have hU := VectorTest.magnetic (box l) u
  refine hm'.2.2 (π := π) (o := o) (F := fun i => place (center o l i) z (residual F U c))
    hl (fun i _ => (hf.sub hU c).place _ _) (fun i _ =>
      residual_zero hν.window hD hf hU hpos.ne' _ _) ?_ hw j
  intro i hi v hv hle
  have hu' := hq.le.trans hv
  have hlocal := hπ.mono (cover o hl hi hN.le hle)
  have hw' := (wide hl hu').1
  exact r.residual_graph g hl hu' hm hlocal (hd π _ _ (by omega) hlocal)
    hu hf hF hc hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
