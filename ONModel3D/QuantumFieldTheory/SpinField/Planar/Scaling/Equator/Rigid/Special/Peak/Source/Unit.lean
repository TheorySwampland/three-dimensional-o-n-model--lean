module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Mirror

/-! Use the full radial scalar, its physical gradient and the
exchange integral on a single realization of the visit. The resulting
subsequence has both the unit mirror estimate and every source limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Critical Filter Set MeasureTheory Stress.Fixed
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Peak Peak.Wall Peak.Curvature
open Selection.Observation.Estimate.Discrete (Raw signal)
open WallFilter
open scoped Topology

variable {V : ℝ → Raw} {T : Template (signal V)} {t₀ α κ ξ K γ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O : Set Z} {m : Z → ℝ}
    {E : Correction Y F O m (signal V) t₀} {w : Cutoff}

theorem unit_limit (hν : IsFreeBoundaryState betaChi ν)
    (ht : Table V T α κ ξ t₀ K) (hβ : E.β < ξ) (G : Identity E w γ)
    {z : ℕ → Sample} (hz : ∀ i, Sample.Valid E (z i))
    (hd : Tendsto (Sample.depth ∘ z) atTop atTop)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {A : Fiber} [CompleteSpace A.E] {C : Frame A (u : Filter ℕ)}
    {S : Thermal.Exclusion.Delete.Exterior.Motion A}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : A.E → H} {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    (he : Width.Evolution C S (fun n => terminal (z n).j) j J l p)
    {band : ℝ → Submodule ℂ H} (L : Ladder band)
    {U W : H} {i : Fin 3}
    (hU : U ∈ band 3) (hM : ∀ a b, L.M 3 a b U = 0)
    (h₁ : ∀ a b, L.K (3 - 1) a (L.K 3 b U) = 0) (hW : L.P 3 i U = (-3 : ℝ) • W)
    (hread : Width.Reading C (fun n => terminal (z n).j) j
      (Width.normalized T (fun j => (z j).j) (Sample.size E ∘ z)) 1 (Width.output J l p 1 W))
    {P : PairField} {D : ℝ → Point 2 → ℝ} {d : ℝ}
    (hp : SphericalPair (constantKernel P) D d ‖U‖)
    (hr : Reflects P d) (ha : Approximates u (fun j => G.quotient (z j)) P d) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
      9 * B ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun j => G.quotient (z (k j)) t s)
        atTop (𝓝 (Peak.Curvature.response I d s))) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Shell.mirror ν (T.X (z (k j)).j) (terminal (z (k j)).j) ≤
        (B + ε) * Sample.size E (z (k j)) := by
  have hs := Width.sample ht hβ hz hd
  have hb (ε : ℝ) (hε : 0 < ε) :=
    hs.upper_at_unit hν hu he.norm he.heats hread hε
  obtain ⟨k, hk, hl, hv⟩ := (ha.moving hr hp).extract hu hs.positive hb
  exact ⟨k, hk, ‖U‖, ‖W‖, d, _, scalar_gradient_bound L hU hM h₁ hW, hp.pairing, hl, hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
