module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Mass

/-! The exterior point may be chosen on a sparse dyadic sequence.
Its competitors only enter after its distance has been fixed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open MeasureTheory Filter Critical Uniqueness
open Delete.Exterior (limits)
open Exclusion.Detection.Positive.Axial (far far_limit)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {U : Ultrafilter ι} {j : ι → ℕ} {t : ℝ} {χ : Γ}
  {h : Realizes ν S p u Q} {P : ι → Pair}

namespace Patch

/-- The target experiment is retained at the specified label. -/
def Opened (h : Realizes ν S p u Q) (U : Ultrafilter ι) (j : ι → ℕ)
    (P : ι → Pair) (t : ℝ) (χ : Γ) : Prop :=
  ∃ (A : ι → Finset Site) (c : Cut (U : Filter ι) A)
    (L : ι → Spin → Γ) (G : ι → Γ → Pair),
    (∀ i, G i χ = P i) ∧ Contest (U : Filter ι) G χ A ∧
    c.Local h j t L ∧ c.Measures G χ L

theorem Opened.clear (ho : Opened h U j P t χ) (hS : IsRawField S) (hχ : χ ≠ 0) :
    Clear h (U : Filter ι) j P t := by
  obtain ⟨A,c,L,G,he,hc,ha,hb⟩ := ho
  rw [← show (fun i => G i χ) = P from funext he]
  exact Cut.clear hS hχ hc ha hb

end Patch

namespace Distance

variable {I K : Type} {l : Filter I} {m : Filter K} {k : I → ℕ}
  {V : Ultrafilter (ℝ × K × I)} {f : ℝ × K × I → Pair} {d C : ℝ}

theorem dyadic (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hk : Tendsto k l atTop) (hw : Current.BoundedTwist)
    (hb : SourceBounds (limits l m) (fun z => u (k z.2.2)) f d C)
    (hm : Tendsto (fun z : ℕ × K × I =>
      (Exclusion.Detection.source (f (far z.1,z.2))).real Set.univ)
      (atTop.curry (m.curry l)) (𝓝 1))
    (hu : Uniform l m (u ∘ k) f) (hV : (V : Filter _) ≤ limits l m)
    (hχ : χ ≠ 0)
    (ho : ∀ t > (0:ℝ), ∃ᶠ r : ℕ in atTop, Patch.Opened h (V.map Prod.snd)
      (fun z => k z.2) (fun z => f (far r,z)) t χ) :
    Exclusion.Magnetic (V : Filter _) (fun z => k z.2.2) f h := by
  refine slice h hν hS hp hk hw hb (hu.dyadic hm) hu hV fun t ht => ?_
  intro hbad
  exact (ho t ht) ((far_limit.eventually hbad).mono fun _ h₁ h₂ => h₁ (h₂.clear hS hχ))

end Distance
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
