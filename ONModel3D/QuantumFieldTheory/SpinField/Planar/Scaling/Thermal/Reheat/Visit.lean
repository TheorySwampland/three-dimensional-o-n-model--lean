module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Contact

/-! Favorable mesh indices may be chosen after each continuum radius.
Different component labels can use different diagonal sequences, all
realizing the same endpoint with the same unit normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Drop (axial)
open StatisticalMechanics.PhaseDiagram
open UniqueCFT.Kelvin (positions)
open Infrared (zoom)
open Length (Band)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
  {G : ℝ → ℝ} {η c C Δ : ℝ} {s : ℕ → ℝ} {V : Set (Point 2)}

/-- The test is made on the actual inverse temperature at the current
heated mesh. No adjustment of the thermal parameter is allowed. -/
def RowTest (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (P : FieldLaw 2) (G : ℝ → ℝ) (Y : FieldLaw 2) (A : ℝ → Spacing → Prop) : Prop :=
  ∃ (s : ℕ → ℝ) (hs : ∀ i, 0 < s i), Tendsto s atTop atTop ∧
    Tendsto (zoom P G ∘ s) atTop (𝓝 Y) ∧ ∃ᶠ i in atTop, ∃ᶠ j in atTop,
      A (coupling T q u j) (zoomMesh _ (hs i) (reciprocal _ (hu j)))

theorem RowTest.realization {A : ℝ → Spacing → Prop}
    (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (ht : RowTest T q u h.pos P G Y A) :
    ∃ (b : ℕ → Band) (a z : ℕ → Spacing), Realization S b a z Y ∧
      ∃ᶠ i in atTop, A (b i) (a i) := by
  obtain ⟨s, hs, hu, hy, ha⟩ := ht
  obtain ⟨good, he, hd⟩ := ho.common_rows hS h hT hq hz hl hg hc hs hu hy
  let W i j := A (coupling T q u j) (zoomMesh _ (hs i) (reciprocal _ (h.pos j)))
  have hv (i) : ∃ j, good i j ∧ ((∃ᶠ k in atTop, W i k) → W i j) := by
    by_cases hm : ∃ᶠ k in atTop, W i k
    · obtain ⟨j, hj, hg'⟩ := (hm.and_eventually (he i)).exists
      exact ⟨j, hg', fun _ => hj⟩
    obtain ⟨j, hj⟩ := (he i).exists
    exact ⟨j, hj, fun h' => (hm h').elim⟩
  choose v hv hw using hv
  exact ⟨_, _, _, (hd v hv).1.realization ho.strict.positive, ha.mono hw⟩

def RowInversion (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (P : FieldLaw 2) (G : ℝ → ℝ) (Y : FieldLaw 2) (Δ : ℝ) (V : Set (Point 2)) : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ s : Fin n → Bool, Reconstruction.Balanced s →
    ∀ x : Config 2 n, Function.Injective x → (∀ i, x i ∈ V) →
    ∀ ε > (0 : ℝ), RowTest T q u hu P G Y (fun β a =>
      cellCharge β a s x - FirstZero.Ball.weight (-Δ) x * cellCharge β a s (positions x) ≤
        ε * axial (XY.freeState β) (meshRadius a) ^ (n/2))

theorem RowInversion.inversion (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos G) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (hi : RowInversion T q u h.pos P G Y Δ V) :
    Inversion S Y Δ V := by
  intro n hn s hs x hx hv ε hε
  exact (hi n hn s hs x hx hv ε hε).realization hS h hT hq hz hl ho hg hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
