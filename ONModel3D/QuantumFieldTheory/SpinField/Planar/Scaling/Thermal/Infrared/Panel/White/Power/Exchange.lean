module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Pilot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Window.Replacement
import Mathlib.Tactic.Linarith

/-! Replace a child in a table of true and magnetic records. The
remainder is uniform over the exterior table and its support size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Gap.Report (Test)
open White.Energy
local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N)

/-- All exterior data remain present on both branches. -/
def Exchange (e : ℝ) : Prop :=
  ∀ (i : ℕ), i < t.f → ∀ o : Site,
    neighborhood (move o (box (t.outerRadius i))) ⊆ t.parent o i →
      ∀ (L : Finset Site) (J : Finset (Site × ℕ)), Disjoint L (t.parent o i) →
        (o,i) ∉ J →
        (∀ p ∈ J, ∀ j, DependsOn (fun σ => t.θ * t.pilot p σ j)
          (↑(t.parent o i) : Set Site)ᶜ) →
      ∀ f, Test f 1 → DependsOn f (↑(t.parent o i) : Set Site)ᶜ →
        t.benefitAt f (L ∪ t.child o i) J ≤
          (1-t.continuation i)*t.benefitAt f L (insert (o,i) J) +
            t.continuation i*t.benefitAt f (L ∪ t.parent o i) J + e

theorem exchange_price (ht : Current.BoundedTwist) (k : ℕ) (hk : Even k) (hk' : 2 ≤ k) :
    ∃ (T : ℕ) (B A M : ℝ), 2 ≤ T ∧ 1 ≤ B ∧ 0 < A ∧ 0 < M ∧
      ∀ {b : Length.Band} {R : ℕ} {N : ℝ} (t : Grid (XY.freeState b) R N),
        (R:ℝ)*m b ≤ 1 → (T:ℝ) ≤ N^t.σ → t.θ*B ≤ 1 → A^2*t.θ ≤ 1 →
        t.Bounded → t.Exchange (M * (N^(-(epsilon t.α * Plan.Scale.step t.J)/2))^k) := by
  obtain ⟨T,B,A,M,hT,hB,hA,hM,hr⟩ := Compare.Window.replacement ht k hk hk'
  refine ⟨T,B,A,M,hT,hB,hA,hM,?_⟩
  intro b R N t hm ht' hb ha hw i hi o ho L J hL hJ hP f hf hof
  let D := move o (box (t.outerRadius i))
  have hD : D ⊆ t.parent o i := (subset_neighborhood D).trans ho
  have hQ : (↑(t.parent o i) : Set Site)ᶜ ⊆ (D : Set Site)ᶜ :=
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hD)
  have hν := XY.freeState_free (Length.in_band b.property).1.le
  have hμ := stable (inRegion_of_gibbs (free_isGibbs hν) D D (Finset.Subset.refl _))
  obtain ⟨E,hE,he,h⟩ := hr b o _ _ _ (t.start i).1 (t.start i).2 (t.separated ht' i)
    (t.wall_mass hm hi) _ _ t.theta_pos hb (t.signal_le hi ha) (t.half hi)
  have hcost : Trial.Relay.cost (XY.freeState b) (t.length i) (t.outerRadius i) /
      t.continuation i ≤ N^(-(epsilon t.α * Plan.Scale.step t.J)/2) :=
    t.resolution.relative_cost (t.height_nonneg i) (t.finish hi)
  have hle := he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg
    (Kernel.cost_pos b _ _).le (t.half hi).1.le) hcost k) hM.le)
  refine le_trans ?_ (add_le_add le_rfl hle)
  refine branch (L := L) (A := t.child o i) (C := t.parent o i)
    (r := t.continuation i) (f := f) hμ hJ hw
    (fun p hp j => (hP p hp j).mono hQ)
    (hE.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro ρ _ hu
  rw [t.pilot_eq o hi]
  exact h ρ hu L _ _ (hL.mono_right hD) (Finset.sdiff_subset.trans ho)
    (t.child_subset o i) f hf (hof.mono hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
