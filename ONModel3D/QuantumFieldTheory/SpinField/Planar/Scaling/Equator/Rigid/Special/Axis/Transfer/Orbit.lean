module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source

/-! A quiet dilation orbit has a supporting magnetic law with a strict power.
The full magnetic word criterion is applied to the same law and physical windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Set Critical Collision NonGaussian Orbit
open Selection.Speed (spacing)
open Equator.Quiet (centres width centres_subset)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2}
    {M : ℕ → ℝ → ℝ} {T w : ℕ → ℝ} {D : ℝ}
    {E : FieldLaw 2 → Type*} [∀ Q, NormedAddCommGroup (E Q)]
    [∀ Q, InnerProductSpace ℂ (E Q)] [∀ Q, CompleteSpace (E Q)]
    {N : ∀ Q, ℝ → Network (E Q)} {Y : ∀ Q, ℝ → (ℝ → ℝ) → E Q}

local notation "F" => centres (law ν S (probeUnit ν S p) ∘ spacing) M T (width D)

/-- The support point is approached inside the original dilation orbit and has an exact magnetic power. -/
theorem power_in_orbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Equator.Quiet.Bounded M) (ht : Window.Transport M T w D)
    (hP : P ∈ F) (hm : ∀ Q ∈ F, Windows (axialSpectrum Q) (N Q) (Y Q)) :
    ∃ Q ∈ F, ∃ (s : ℕ → ℝ) (q : ℝ),
      Tendsto (fun i => timeAct p (s i) P) atTop (𝓝 Q) ∧
      1 < q ∧ q < 3/2 ∧ 0 < line Q 1 ∧
      ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q) := by
  obtain ⟨Q,hQ,s,q,hs,hq,hq',hy,hmajor,_⟩ := quiet hν hS hp hb ht hP
  have hY := hm Q hQ
  have hcluster := centres_subset (probe_trajectory hν hS hp) hQ
  have hpower := magnetic_power hν hS hp hcluster (zero_lt_one.trans hq) hy hmajor
    hY.gram hY.local_support hY.approximants
  exact ⟨Q,hQ,s,q,hs,hq,hq',hy,hpower⟩

/-- The full word criterion gives a primary law approached along a sequence of dilations. -/
theorem primary_in_orbit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Equator.Quiet.Bounded M) (ht : Window.Transport M T w D)
    (hP : P ∈ F) (hm : ∀ Q ∈ F, Windows (axialSpectrum Q) (N Q) (Y Q))
    (hw : ∀ Q ∈ F, Windows (axialSpectrum Q) (N Q) (Y Q) →
      ∀ q : ℝ, 1 < q → q < 3/2 → 0 < line Q 1 →
        (∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q)) → Q ∈ primaryLaws ν S p) :
    ∃ Q ∈ primaryLaws ν S p, ∃ s : ℕ → ℝ,
      Tendsto (fun i => timeAct p (s i) P) atTop (𝓝 Q) := by
  obtain ⟨Q,hQ,s,q,hs,hq,hq',hy,hpower⟩ := power_in_orbit hν hS hp hb ht hP hm
  exact ⟨Q,hw Q hQ (hm Q hQ) q hq hq' hy hpower,s,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
