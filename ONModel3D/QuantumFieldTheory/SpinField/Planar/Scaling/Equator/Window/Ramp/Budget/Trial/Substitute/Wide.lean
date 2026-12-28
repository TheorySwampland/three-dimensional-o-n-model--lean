module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Wide

/-! The wired response on each retained mixed posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}


open Plan.Scale
open Relay (Wired TrialThreshold)

variable {η μ : Channel.State} {o : Site} {α C K N h x : ℝ} {r : ℕ}
    {T Q : Finset Site} {j : Tag} {E : Set Sample} {g : Channel.Field → Fin 2 → ℝ}

/-- Variation of the inner true-angle density after the outer wall
has been fixed. Both densities are taken against the same product Haar law. -/
def angular (η : Channel.State) (X : ℝ) (U J Q T : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :=
  ∫ y, |Magnetic.nextDensity η X U J D A p Q y -
    windowDensity 2 Q (betaChi, updateLaw betaChi T p.1.1) y| ∂reference 2 Q

/-- The companion measurement for a clipped trial pair. -/
def trialError (η : Channel.State) (X : ℝ) (U J T : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (j : Tag) (p : Sample) (i : Fin 2) :=
  (Magnetic.prediction η X U J D A p j i -
    Relay.bare betaChi T j.2.1 j.2.2 p.1.1 i) ^ 2

/-- On all good histories, compare the true posterior to the actual
trial pair with the probability prescribed by the current level. -/
theorem wide (t : Level ν α C N h r x) (hh : h ≤ margin α / 16384)
    (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (hμ : Relay.Reference ν μ (move o (box (wallRadius r N α h x))))
    (hQ : Q ⊆ move o (box (2 * radius r N x)))
    (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hw : Wired ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K)
    (hs : Wired ν μ o (2 * radius r N x) (wallRadius r N α h x) K)
    (hg : ∀ i, Continuous fun τ => g τ i) (hg' : ∀ τ i, |g τ i| ≤ 1)
    (hj : j.2 = (Relay.offset o (trialRadius r N α h x), trialWeight ν r N α h x))
    (e : Exclusion L Z D A E)
    (he : ∀ p : Sample, p ∉ E → Relay.budget betaChi μ T (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) g p.1.1 ≤ Relay.limit ν α N h r x)
    (hv : ∀ p ∉ E, angular η X U (L ∪ Z) Q T D A p ≤ N ^ (-(margin α / 4096)))
    (ht : ∀ p ∉ E, ∀ i, trialError η X U (L ∪ Z) T D A j p i ≤ N ^ (-(margin α / 4096))) :
    ∀ p, Compares η X U L Z Q D A j E
      (keep α h (Plan.Scale.Q ν r N) (Plan.Scale.D ν r N) N x) p := by
  intro p a b
  let k := inner η X U L Z Q D A p
  let m := trialResponse η X U L Z D A j p
  let σ := fillRegion Z p.1.1
  let ρ := (reference 2 Z).restrict (good E Z p)
  have hμ' : ResamplesWindow betaChi Q μ :=
    (hμ.inside Q (hQ.trans (Relay.cube_inside o
      ((Relay.room_twice t).trans t.radii.2.1.le)))).window
  have hcont : Continuous k.uncurry := Magnetic.continuous_nextDensity η X U L D A p Z Q
  have hpos : ∀ z y, 0 < k z y := fun _ _ => Magnetic.nextDensity_pos ..
  have hm : ∀ i, Continuous fun z => m z i := Magnetic.continuous_prediction η X U L D A p Z j
  have hb : ∀ z i, |m z i| ≤ 1 / 4 := fun _ _ => Magnetic.prediction_bound ..
  have hgood : ∀ᵐ z ∂ρ, fill Z (p,z) ∉ E := ae_restrict_mem (e.measurable_good p)
  have he' : ∀ᵐ z ∂ρ, Relay.budget betaChi μ T (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) g (σ z) ≤ Relay.limit ν α N h r x :=
    hgood.mono fun z hz => he (fill Z (p,z)) hz
  have hv' : ∀ᵐ z ∂ρ, (∫ y, |relative betaChi μ Q k z y -
      Relay.channel betaChi μ T Q (σ z) y| ∂Relay.base μ Q) ≤ N ^ (-(margin α / 4096)) := by
    filter_upwards [hgood] with z hz
    rw [variation hμ']
    exact hv _ hz
  have ht' : ∀ᵐ z ∂ρ, ∀ i, (m z i - Relay.bare betaChi T (Relay.offset o (trialRadius r N α h x))
      (trialWeight ν r N α h x) (σ z) i) ^ 2 ≤ N ^ (-(margin α / 4096)) := by
    filter_upwards [hgood] with z hz i
    have ht₀ := ht _ hz i
    rw [trialError, hj] at ht₀
    exact ht₀
  have ha := Relay.compare_wide t hh u hk hμ hQ hT hw hs hg hg' (continuous_fill Z p.1.1)
    (continuous_relative betaChi μ hcont) (relative_pos betaChi μ hpos) hm hb he' hv' ht' a b
  rw [prior_relative hμ' hcont hpos a b] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
