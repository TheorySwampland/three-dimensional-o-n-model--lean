module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Resume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Wall
import Mathlib.Tactic.Positivity

/-! Both wall cuts and the restoration price in the same local entropy
table, with the terminal and all old answers fixed, in every row. -/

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

open UniqueCFT.Entropy
open Magnetic (Entry Inside old labels localH)
open scoped Real

variable {F B G T H : Finset Magnetic.Entry} {Q : Finset Site} {j : Magnetic.Tag} {E : Set Magnetic.Sample} {a C b : ℝ}

namespace Frame
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Frame

variable (s : Frame β ν U P L Z D A) (w : Screen U P Z A) (r : Screen U P Q A)
include s

/-- Substitute at the outer wall, descend from the intermediate wall
to the current observation, then restore the omitted Gaussian rows.
The estimate is on the local entropy table used in the stopping plan. -/
theorem resume (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hf : Magnetic.Inside r.V F)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares β ν X U L Z Q D A j E a p)
    {d : ℝ} (hcost : Integrable (s.overhead E X) (Magnetic.law ν X A) ∧
      (∫ p, s.overhead E X p ∂Magnetic.law ν X A) ≤ d)
    (Y : Panel)
    (hy : cmi (Magnetic.localH ν X U) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L D) A ∪ F) (Magnetic.old Y.read) ≤ b) :
    Comparison (Magnetic.localH ν X U) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L D) A ∪ Magnetic.old Y.read)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      (d + b) := by
  have hd : Disjoint P Q := (subset_sdiff.mp hq).2.symm.mono_left subset_union_right
  have ht := s.compare w e ha hb hq hi hj hn hg hcost
  have hu := (Screen.inside r) s.region s.history s.target s.before.white hd hf ht
  have hm : Magnetic.Inside U (Magnetic.fresh {j}) :=
    Magnetic.inside_fresh.mpr fun k hk => by rw [mem_singleton.mp hk]; exact hj.trans w.cover
  have hv := hu.localize (Magnetic.inside_truth.mpr s.target)
    (Magnetic.inside_record s.history s.before.white s.before.trial)
    (fun i hi' => (hf i hi').trans r.cover) hm (Magnetic.inside_truth.mpr w.wall)
  exact (hv.restore (Magnetic.submodular s.before.window X)
    (Magnetic.old_disjoint (truth_read P Y)) ha hb).weaken (add_le_add_right hy _)

end Frame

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

open Magnetic (Entry Inside labels localH)
open scoped Real

variable {F : Finset Magnetic.Entry} {Q : Finset Site} {j : Magnetic.Tag} {E : Set Magnetic.Sample} {a C b : ℝ}
    {Y : Panel}

/-- Both wall cuts in the local information table. The omitted white
panels can then be restored separately or jointly. -/
theorem Frame.project (s : Frame β ν U P L Z D A) (w : Screen U P Z A) (r : Screen U P Q A)
    (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hf : Magnetic.Inside r.V F)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares β ν X U L Z Q D A j E a p)
    (hcost : Integrable (s.overhead E X) (Magnetic.law ν X A) ∧
      (∫ p, s.overhead E X p ∂Magnetic.law ν X A) ≤ b) :
    Comparison (Magnetic.localH ν X U) (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a b := by
  let Y : Panel := ⟨∅, fun _ => 0⟩
  have hy : UniqueCFT.Entropy.cmi (Magnetic.localH ν X U) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L D) A ∪ F) (Magnetic.old Y.read) ≤ 0 := by
    simp [Y,UniqueCFT.Entropy.cmi,Magnetic.old,Panel.read]
  simpa only [Y,Panel.read,image_empty,Magnetic.old,union_empty,add_zero] using
    s.resume w r e ha hb hq hi hj hn hf hg hcost Y hy

/-- A single replacement with a white panel in the original budget. -/
theorem Background.replace (s : Background β ν U J P W L Z D A Y)
    (w : Screen U P Z A) (r : Screen U P Q A)
    (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hf : Magnetic.Inside r.V F)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares β ν X U L Z Q D A j E a p)
    (hc : 0 ≤ C)
    (h : ∀ B : Set White.Sample, (∫ q in B, max (Centered.increment β ν X U J P W Y q) 0
      ∂White.law ν X) ≤ C * √((White.law ν X).real B))
    (he : (Magnetic.law ν X A).real E ≤ 1/25) :
    Comparison (Magnetic.localH ν X U) (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      ((C + 5) * √((Magnetic.law ν X A).real E)) :=
  s.frame.project w r e ha hb hq hi hj hn hf hg (s.charge e X hc h he)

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

open Magnetic (Entry Inside labels localH)
open scoped Real
variable {b c d : ℝ} {Y : Panel} {F : Finset Magnetic.Entry}

/-- The case with an initial Gaussian record, including finite volumes. -/
theorem Background.level (s : Background β η U J P W L Z D A Y)
    (w : Screen U P Z A) (v : Screen U P Q A)
    (t : Plan.Scale.Level β ν α C N h r x) (hh : h ≤ margin α / 16384)
    (u : Relay.TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (a : Relay.Prepared β ν μ η o T (L ∪ Z) α K N h x r b)
    (hQ : Q ⊆ move o (box (2 * Plan.Scale.radius r N x)))
    (hT : move o (box (wallRadius r N α h x)) ⊆ T)
    (hj : j.2 = (Relay.offset o (trialRadius r N α h x), trialWeight ν r N α h x))
    (ht : T ⊆ U \ (L ∪ Z)) (hn : neighborhood T \ T ⊆ L ∪ Z)
    (z : Perturbation β η X U L Z Q D A j (N ^ (-(margin α / 4096))) c E)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hs : j.2.1 ⊆ w.V)
    (hf : Magnetic.Inside v.V F) (hj' : j ∉ A) (hd : 0 ≤ d)
    (hcost : ∀ B : Set White.Sample, (∫ q in B, max (Centered.increment β η X U J P W Y q) 0
      ∂White.law η X) ≤ d * √((White.law η X).real B))
    (he : b + c ≤ 1/25) :
    Comparison (Magnetic.localH η X U) (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z))
      (Plan.Scale.keep α h (Plan.Scale.Q ν r N) (Plan.Scale.D ν r N) N x)
      ((d + 5) * √(b + c)) := by
  obtain ⟨B,hB,hc,hg⟩ := combined t hh u hk a hQ hT hj
    s.frame.region s.frame.before.enlarged ht hn z
  exact (s.replace w v hB (keep_pos t.pos _ _ _ _ _).le
    (t.profile.keep_lt_one t.large t.start t.finish).le hq hi hs hj' hf hg hd hcost
    (hc.trans he)).weaken (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by positivity))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
