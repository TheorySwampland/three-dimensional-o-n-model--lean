module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Track

/-! Pair a positive-degree word coefficient with a local test
and remove the constant part of the true law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N i : ℕ} {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {F : ℕ → Row (Test.tests A) X} {R S : ℕ → ℕ}
    {f : ∀ s, (↥(box (R s)) → A) → ℝ} {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {C : ℝ}

open Reverse (normAt normAt_nonneg normAt_mono)
open Meet.Resolvent (Sequence)
open Meet.Posterior (Base)
open Meet.Detection (signal)
open Chain.Scale.Report (layers)

variable [MeasurableSpace A] [BorelSpace A]
    {z : ℕ → ℤ → Letters A} {d : ℕ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {b : Base ℕ X (Test.Dual A)}

variable {Y : ℕ → Letters A}

def coefficient (W : ℤ → Reference.Expansion ℕ A X)
    (k s : ℕ) (i : ℤ) (N : ℕ) (f : Reverse.Test A N) :=
  ∑ x, f x • W i (box N) x s (k+1)

omit [MeasurableSpace A] [BorelSpace A] in
theorem coeff_eq (s : ℕ) (i : ℤ) (N : ℕ) (f : Reverse.Test A N) (k : ℕ) :
    coefficient ((Test.tests A).cylinders.words b r) k s i N f =
      (evaluate N f).compContinuousMultilinearMap
        (Kernel.functional (layer (r s)) i (k+1)) := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hw (x : ↥(box N) → A) : (Test.tests A).cylinders.words b r i (box N) x s (k+1) v =
      (r s (k+1) v i).2 ((Test.tests A).word (box N) x) := by
    change signal b r i s (k+1) v ((Test.tests A).word (box N) x) = _
    simp only [signal,FormalMultilinearSeries.add_apply,
      constFormalMultilinearSeries_apply_succ,zero_add]
    rfl
  change coefficient _ k s i N f v =
    (r s (k+1) v i).2 ((Test.tests A).expand (box N) f)
  simp only [coefficient,_root_.sum_apply,_root_.smul_apply,hw,
    Tests.expand,map_sum,map_smul]

omit [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
theorem uniform_norm [MeasurableSingletonClass A] (ha : PositiveScale l a)
    (z : ℕ → ℤ → Letters A) (d : ℕ)
    {P : ℕ → ℤ → ∀ M : ℕ, Reverse.Test A M → Prop}
    (h : ∀ i : Position l a, ∀ L : ℕ → ℕ, Slow l a (fun s => (L s:ℝ)) →
      ∀ f : ∀ s, Reverse.Test A (L s),
      (∀ᶠ s in l, normAt (z s (i.val s)) d (f s) ≤ 1) →
      ∀ᶠ s in l, P s (i.val s) (L s) (f s)) (B : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s →
    ∀ M : ℕ, (M:ℝ) ≤ window a s^B →
    ∀ f : Reverse.Test A M, normAt (z s i) d f ≤ 1 → P s i M f := by
  have sel (s : ℕ) (i : ℤ) (M : ℕ) : ∃ f : Reverse.Test A M, normAt (z s i) d f ≤ 1 ∧
      (P s i M f → ∀ g, normAt (z s i) d g ≤ 1 → P s i M g) := by
    by_cases bad : ∃ f, normAt (z s i) d f ≤ 1 ∧ ¬ P s i M f
    · obtain ⟨f,hf,hb⟩ := bad
      exact ⟨f,hf,fun hp => (hb hp).elim⟩
    exact ⟨0,Reverse.normAt_bound _ _ zero_le_one (fun _ => by simp),
      fun _ g hg => Classical.byContradiction fun hh => bad ⟨g,hg,hh⟩⟩
  choose F hF using sel
  have hu := uniform (A := A) (P := fun s i M _ => P s i M (F s i M)) ha
    (fun i L hL _ _ => h i L hL (fun s => F s (i.val s) (L s)) (.of_forall fun s => (hF s _ _).1)) B
  filter_upwards [hu] with s hs i hi M hm
  exact (hF s i M).2 (hs i hi M hm 0 (fun x => by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
