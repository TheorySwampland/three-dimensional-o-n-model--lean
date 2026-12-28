module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Replace
import Mathlib.Tactic.Positivity

/-! At one scale, the two actual experiments have the prescribed
stopping probabilities and a single square-root event charge. -/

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

open Magnetic (Entry Inside labels localH)
open scoped Real
variable {b c d : ℝ} {Y : Panel} {F : Finset Entry}

/-- The case with an initial Gaussian record, including finite volumes. -/
theorem Background.level (s : Background η U J P W L Z D A Y)
    (w : Screen U P Z A) (v : Screen U P Q A)
    (t : Level ν α C N h r x) (hh : h ≤ margin α / 16384)
    (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (a : Relay.Prepared ν μ η o T (L ∪ Z) α K N h x r b)
    (hQ : Q ⊆ move o (box (2 * radius r N x)))
    (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hj : j.2 = (Relay.offset o (trialRadius r N α h x), trialWeight ν r N α h x))
    (ht : T ⊆ U \ (L ∪ Z)) (hn : neighborhood T \ T ⊆ L ∪ Z)
    (z : Perturbation η X U L Z Q D A j (N ^ (-(margin α / 4096))) c E)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hs : j.2.1 ⊆ w.V)
    (hf : Inside v.V F) (hj' : j ∉ A) (hd : 0 ≤ d)
    (hcost : ∀ B : Set White.Sample, (∫ q in B, max (Centered.increment η X U J P W Y q) 0
      ∂White.law η X) ≤ d * √((White.law η X).real B))
    (he : b + c ≤ 1/25) :
    Comparison (localH η X U) (Magnetic.old (truth P)) (labels (White.labels L D) A)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z))
      (keep α h (Plan.Scale.Q ν r N) (Plan.Scale.D ν r N) N x)
      ((d + 5) * √(b + c)) := by
  obtain ⟨B,hB,hc,hg⟩ := combined t hh u hk a hQ hT hj
    s.frame.region s.frame.before.enlarged ht hn z
  exact (s.replace w v hB (keep_pos t.pos _ _ _ _ _).le
    (t.profile.keep_lt_one t.large t.start t.finish).le hq hi hs hj' hf hg hd hcost
    (hc.trans he)).weaken (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by positivity))

/-- The case with an initial record of true angles only. -/
theorem Setting.level (s : Setting η U J P W L Z D A)
    (w : Screen U P Z A) (v : Screen U P Q A)
    (t : Level ν α C N h r x) (hh : h ≤ margin α / 16384)
    (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (a : Relay.Prepared ν μ η o T (L ∪ Z) α K N h x r b)
    (hQ : Q ⊆ move o (box (2 * radius r N x)))
    (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hj : j.2 = (Relay.offset o (trialRadius r N α h x), trialWeight ν r N α h x))
    (ht : T ⊆ U \ (L ∪ Z)) (hn : neighborhood T \ T ⊆ L ∪ Z)
    (z : Perturbation η X U L Z Q D A j (N ^ (-(margin α / 4096))) c E)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hs : j.2.1 ⊆ w.V)
    (hf : Inside v.V F) (hj' : j ∉ A) (hd : 0 ≤ d)
    (hcost : ∀ B : Set Channel.Field,
      (∫ σ in B, max (increment η J P W σ) 0 ∂η.toMeasure) ≤ d * √(η.toMeasure.real B))
    (he : b + c ≤ 1/25) :
    Comparison (localH η X U) (Magnetic.old (truth P)) (labels (White.labels L D) A)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z))
      (keep α h (Plan.Scale.Q ν r N) (Plan.Scale.D ν r N) N x)
      ((d + 3) * √(b + c)) := by
  obtain ⟨B,hB,hc,hg⟩ := combined t hh u hk a hQ hT hj
    s.region s.before.enlarged ht hn z
  exact (s.replace w v hB (keep_pos t.pos _ _ _ _ _).le
    (t.profile.keep_lt_one t.large t.start t.finish).le hq hi hs hj' hf hg hd hcost
    (hc.trans he)).weaken (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
