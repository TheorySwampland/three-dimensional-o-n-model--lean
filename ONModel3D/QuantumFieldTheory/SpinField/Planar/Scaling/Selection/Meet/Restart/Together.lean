module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Chains
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Return

/-! Transport the one-table comparison to the two actual chains.
They end at the same ideal sensor on the same angular samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open MeasureTheory Filter Critical NonGaussian Stress
open Recovery.Letter Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d Δ : ℝ} (h : Tag.Fits ν ε f R e d)
    {ψ : RealTest} {freq : ℝ} {g : J → RealTest} {m : ℕ} {z t : ℝ}

theorem comparison {X : Type} [Fintype X] (U : ∀ L, Sensor X 0 L)
    {a b : ℕ} (P : Sensor X 0 a) (Q : Sensor X 0 b)
    (he : a = b) (hr : ∀ σ, P.read σ = Q.read σ) (hm : Tag.Match ν d Q (U b)) :
    Tag.Match ν d P (U a) := by
  subst b
  have he' : P = Q := by
    cases P
    cases Q
    congr 1
    exact funext hr
  exact he'.symm ▸ hm

theorem same_width (L n : ℕ) :
    combine (extent m n) (combine m L) = combine (extent m (n+1)) L := by
  rw [Tag.extent_eq,Tag.extent_eq,Function.iterate_succ_apply _ (n+1)]

variable {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {c : Spacing}

theorem together (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot)
    (ha : ∀ n, ∀ᶠ L in joint hν S p μ c, Tag.Match ν d (row h ψ freq g m z t L n)
      (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L))) (n : ℕ) :
    ∀ᶠ L in joint hν S p μ c,
      let W := combine (extent m n) (combine m L)
      let U := Tag.ideal ν ψ f R h.continuous e freq W
      Tag.Match ν d (longer h ψ freq g m z t n L) U ∧
        Tag.Match ν d (shorter h ψ freq g m z t n L) U := by
  have ht : Tendsto (combine m) (joint hν S p μ c) (joint hν S p μ c) :=
    revisit hν hS hp hμ hΔ hc m 1
  filter_upwards [ha (n+1),ht.eventually (ha n)] with L hL hL'
  exact ⟨comparison (Tag.ideal ν ψ f R h.continuous e freq) _ _ (same_width L n)
    (longer_read h ψ freq g m z t n L) hL,hL'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
