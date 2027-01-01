module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Selected

/-! Choose the common cubic collar and the common ancestor radius before choosing the accuracy of the measured comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset Real Filter
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Survey (sparseCost)
open Magnetic.Word.Probe (Reads)
open Magnetic.Actual.Integrability (Whole)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {j T : ℕ → ℕ}

theorem wide (hj : Tendsto j l atTop) (ht : Long l j T)
    (h : Whole l (Probe.scale j) T q U)
    (hp : ∀ s i S y, 0 < entries (q s i) S y)
    (hu : ∀ s i S, Reads (entries (q s i) S) U s i) (k p B : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*j s → Wide U s i (j s) k p B C := by
  obtain ⟨C,hC,he⟩ := whole hj ht h k p B
  obtain ⟨D,hD⟩ := Probe.payment k p hC
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [he,hj.eventually_ge_atTop 1,(Probe.positive hj).large]
    with s hs h₀ hw i hi x hx S hS I _ F
  have h₁ := one_le_exp_iff.mpr (mul_nonneg hC.le (zero_le_one.trans hw))
  have h₂ := Probe.cost (P := F.mass) (hu s i S) (hp s i S) (Meet.Reading.total ..) h₁
    ⟨F.nonneg,F.one⟩ (hs i hi S hS x hx)
  rw [Probe.window_eq] at h₂
  exact h₂.trans (hD _ h₀)

open Magnetic.Word.Survey (LocalDensity Projects Ancestor)
open Magnetic.Word.Collar (radius capacity small)
open Magnetic.Word.Screen (order)

def Starts (z : Letters A) (U : ℤ → Reference.Expansion ℕ A X) (i : ℤ)
    (B m s j k n : ℕ) (C : ℝ) :=
  ∀ x : X, ‖x‖ ≤ 1 →
    ∃ W P, LocalDensity z (order k) (radius B m j) (small j) (exp (C*(1+j:ℝ))) W P ∧
      Projects z (U i) s x (order k) (radius B m j) (Collar.base j ^ n) W P

omit [MeasurableSingletonClass A] in
theorem starts (ha : Ancestor l (Probe.scale j) T q U) (ht : Long l j T) (k B m : ℕ) :
    ∃ C > (0:ℝ), ∀ n, ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*j s →
      Starts (q s i) U i B m s (j s) k n C := by
  obtain ⟨C,hC,he⟩ := ha (order k) (capacity B m) (Collar.capacity_pos B m)
  refine ⟨C,hC,fun n => ?_⟩
  filter_upwards [he n,ht B] with s hs h₀ i hi x hx
  have hb : B ≤ capacity B m := by unfold capacity; omega
  have hh := hs i (window_bound hb hi) (by omega) (by omega) x hx
  rw [Probe.window_eq] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
