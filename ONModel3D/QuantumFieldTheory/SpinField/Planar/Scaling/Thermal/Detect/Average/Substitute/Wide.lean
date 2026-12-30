module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Cancel

/-! The wired response on each retained mixed posterior, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open Plan.Scale

variable {η μ : Channel.State} {o : Site} {α C K N h x : ℝ} {r : ℕ}
    {T Q : Finset Site} {j : Magnetic.Tag} {E : Set Magnetic.Sample} {g : Channel.Field → Fin 2 → ℝ}

variable (β) in
/-- Variation of the inner true-angle density after the outer wall
has been fixed. Both densities are taken against the same product Haar law. -/
def angular (η : Channel.State) (X : ℝ) (U J Q T : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :=
  ∫ y, |Magnetic.nextDensity β η X U J D A p Q y -
    windowDensity 2 Q (β, updateLaw β T p.1.1) y| ∂reference 2 Q

variable (β) in
/-- The companion measurement for a clipped trial pair. -/
def trialError (η : Channel.State) (X : ℝ) (U J T : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (j : Magnetic.Tag) (p : Magnetic.Sample) (i : Fin 2) :=
  (Magnetic.prediction β η X U J D A p j i -
    Relay.bare β T j.2.1 j.2.2 p.1.1 i) ^ 2

/-- On all good histories, compare the true posterior to the actual
trial pair with the probability prescribed by the current level. -/
theorem wide (t : Plan.Scale.Level β ν α C N h r x) (hh : h ≤ margin α / 16384)
    (u : Relay.TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (hμ : Relay.Reference β ν μ (move o (box (wallRadius r N α h x))))
    (hQ : Q ⊆ move o (box (2 * Plan.Scale.radius r N x)))
    (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hw : Relay.Wired β ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K)
    (hs : Relay.Wired β ν μ o (2 * Plan.Scale.radius r N x) (wallRadius r N α h x) K)
    (hg : ∀ i, Continuous fun τ => g τ i) (hg' : ∀ τ i, |g τ i| ≤ 1)
    (hj : j.2 = (Relay.offset o (trialRadius r N α h x), trialWeight ν r N α h x))
    (e : Exclusion L Z D A E)
    (he : ∀ p : Magnetic.Sample, p ∉ E → Relay.budget β μ T (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) g p.1.1 ≤ Relay.limit ν α N h r x)
    (hv : ∀ p ∉ E, angular β η X U (L ∪ Z) Q T D A p ≤ N ^ (-(margin α / 4096)))
    (ht : ∀ p ∉ E, ∀ i, trialError β η X U (L ∪ Z) T D A j p i ≤ N ^ (-(margin α / 4096))) :
    ∀ p, Compares β η X U L Z Q D A j E
      (Plan.Scale.keep α h (Plan.Scale.Q ν r N) (Plan.Scale.D ν r N) N x) p := by
  intro p a b
  let k := inner β η X U L Z Q D A p
  let m := trialResponse β η X U L Z D A j p
  let σ := fillRegion Z p.1.1
  let ρ := (reference 2 Z).restrict (good E Z p)
  have hμ' : ResamplesWindow β Q μ :=
    (hμ.inside Q (hQ.trans (Relay.cube_inside o
      ((Relay.room_twice t).trans t.radii.2.1.le)))).window
  have hcont : Continuous k.uncurry := Magnetic.continuous_nextDensity η X U L D A p Z Q
  have hpos : ∀ z y, 0 < k z y := fun _ _ => Magnetic.nextDensity_pos ..
  have hm : ∀ i, Continuous fun z => m z i := Magnetic.continuous_prediction η X U L D A p Z j
  have hb : ∀ z i, |m z i| ≤ 1 / 4 := fun _ _ => Magnetic.prediction_bound ..
  have hgood : ∀ᵐ z ∂ρ, Magnetic.fill Z (p,z) ∉ E := ae_restrict_mem (e.measurable_good p)
  have he' : ∀ᵐ z ∂ρ, Relay.budget β μ T (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) g (σ z) ≤ Relay.limit ν α N h r x :=
    hgood.mono fun z hz => he (Magnetic.fill Z (p,z)) hz
  have hv' : ∀ᵐ z ∂ρ, (∫ y, |Substitute.relative β μ Q k z y -
      Relay.channel β μ T Q (σ z) y| ∂Relay.base μ Q) ≤ N ^ (-(margin α / 4096)) := by
    filter_upwards [hgood] with z hz
    rw [variation hμ']
    exact hv _ hz
  have ht' : ∀ᵐ z ∂ρ, ∀ i, (m z i - Relay.bare β T (Relay.offset o (trialRadius r N α h x))
      (trialWeight ν r N α h x) (σ z) i) ^ 2 ≤ N ^ (-(margin α / 4096)) := by
    filter_upwards [hgood] with z hz i
    have ht₀ := ht _ hz i
    rw [trialError, hj] at ht₀
    exact ht₀
  have ha := Relay.compare_wide t hh u hk hμ hQ hT hw hs hg hg' (continuous_fill Z p.1.1)
    (continuous_relative β μ hcont) (Substitute.relative_pos β μ hpos) hm hb he' hv' ht' a b
  rw [prior_relative hμ' hcont hpos a b] at ha
  exact ha

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open Plan.Scale

variable {η μ : Channel.State} {o : Site} {α C K N h x : ℝ} {r : ℕ}
    {T Q : Finset Site} {j : Magnetic.Tag} {E : Set Magnetic.Sample} {g : Channel.Field → Fin 2 → ℝ}

open LayerBridge.Surface (InRegion)
variable {b c v : ℝ}

variable (β) in
/-- The exceptional event when old magnetic and Gaussian answers
disturb the two local readings. -/
structure Perturbation (η : Channel.State) (X : ℝ) (U L Z Q : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (j : Magnetic.Tag) (v c : ℝ) (E : Set Magnetic.Sample) : Prop where
  observable : Exclusion L Z D A E
  rare : (Magnetic.law η X A).real E ≤ c
  outside : ∀ p ∉ E,
    (∫ y, |Magnetic.nextDensity β η X U (L ∪ Z) D A p Q y -
      Magnetic.nextDensity β η X U (L ∪ Z) ∅ ∅ p Q y| ∂reference 2 Q) ≤ v ∧
    ∀ i, (Magnetic.prediction β η X U (L ∪ Z) D A p j i -
      Magnetic.prediction β η X U (L ∪ Z) ∅ ∅ p j i) ^ 2 ≤ v

/-- Combine the bare wall test with the perturbation test, both on
the law of the same experiment. This supplies exactly the histories
used in each two-wall substitution. -/
theorem combined (t : Plan.Scale.Level β ν α C N h r x) (hh : h ≤ margin α / 16384)
    (u : Relay.TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (a : Relay.Prepared β ν μ η o T (L ∪ Z) α K N h x r b)
    (hQ : Q ⊆ move o (box (2 * Plan.Scale.radius r N x)))
    (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hj : j.2 = (Relay.offset o (trialRadius r N α h x), trialWeight ν r N α h x))
    (hη : LayerBridge.Surface.InRegion β U η) (hL : L ∪ Z ⊆ U)
    (ht : T ⊆ U \ (L ∪ Z)) (hn : neighborhood T \ T ⊆ L ∪ Z)
    (d : Perturbation β η X U L Z Q D A j (N ^ (-(margin α / 4096))) c E) :
    ∃ F : Set Magnetic.Sample, Exclusion L Z D A F ∧ (Magnetic.law η X A).real F ≤ b + c ∧
      ∀ᵐ p ∂Magnetic.law η X A, Compares β η X U L Z Q D A j F
        (Plan.Scale.keep α h (Plan.Scale.Q ν r N) (Plan.Scale.D ν r N) N x) p := by
  let B := Relay.rejected β ν μ o T r N α h x
  let F := spinEvent B ∪ E
  have ef : Exclusion L Z D A F :=
    exclusion_union (exclusion_spin a.measurable a.on) d.observable
  refine ⟨F,ef,?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    exact add_le_add ((prob_spin η X A a.measurable).trans_le a.rare) d.rare
  have hi : Q ⊆ T := hQ.trans ((Relay.cube_inside o
    ((Relay.room_twice t).trans t.radii.2.1.le)).trans hT)
  have hs : j.2.1 ⊆ T := by
    rw [hj]
    exact (Relay.offset_subset ..).trans ((Relay.cube_inside o t.radii.2.1.le).trans hT)
  apply ae_of_all
  apply wide t hh u hk a.reference hQ hT a.trial a.inner a.continuous a.bound hj ef
  · intro p hp
    exact le_of_not_gt (fun h' => hp (Or.inl h'))
  · intro p hp
    rw [angular, ← plain_density hη hL ht hn X p hi]
    exact (d.outside p (fun h' => hp (Or.inr h'))).1
  intro p hp i
  rw [trialError, ← plain_prediction hη hL ht hn X p hs]
  exact (d.outside p (fun h' => hp (Or.inr h'))).2 i

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
