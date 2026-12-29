module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Reverse

/-! Conditional independence at a decreasing sequence of separating
regions. The data on either side may change as the region shrinks.
All assertions about shared readings use versions modulo null sets. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Filter MeasureTheory QFTInfra.Foundation
open Strong.Magnetic (info info_le info_mono)

/-- The boundary is the common record of two regions, and separates
their remaining information. This formulation includes indicators
and all real square-integrable readings. -/
structure Markov {Ω : Type*} [m : MeasurableSpace Ω] (ρ : Measure Ω)
    (U V J : MeasurableSpace Ω) : Prop where
  le : J ≤ m
  factor : ∀ X Y : Ω → ℝ, AEStronglyMeasurable[U] X ρ → AEStronglyMeasurable[V] Y ρ →
    MemLp X 2 ρ → MemLp Y 2 ρ → ρ[X * Y | J] =ᵐ[ρ] ρ[X | J] * ρ[Y | J]
  shared : ∀ X : Ω → ℝ, MemLp X 2 ρ →
    (AEStronglyMeasurable[J] X ρ ↔ AEStronglyMeasurable[U] X ρ ∧ AEStronglyMeasurable[V] X ρ)

variable {μ : FieldLaw 2} {U V : Set (Point 2)}
    {A B C D W : ℕ → Set (Point 2)}

/-- The inner approximations allow a split at each finite width.
The outer approximations see the whole separating region at that
width, which puts the limiting observation into both sides. -/
theorem limit (hw : Antitone W) (hs : ∀ n, Conditional μ (A n) (B n) (W n))
    (ha : ProjectionLimit μ.toMeasure (fun n => info (A n)) (info U))
    (hb : ProjectionLimit μ.toMeasure (fun n => info (B n)) (info V))
    (hc : ProjectionLimit μ.toMeasure (fun n => info (C n)) (info U))
    (hd : ProjectionLimit μ.toMeasure (fun n => info (D n)) (info V))
    (hC : ∀ n, W n ⊆ C n) (hD : ∀ n, W n ⊆ D n) :
    Markov μ.toMeasure (info U) (info V) (⨅ n, info (W n)) := by
  let w : ℕ → MeasurableSpace (Field 2) := fun n => info (W n)
  have hm : Antitone w := fun _ _ h => info_mono (hw h)
  have hl (n) : w n ≤ inferInstanceAs (MeasurableSpace (Field 2)) := info_le _
  have hj : (⨅ n, w n) ≤ inferInstanceAs (MeasurableSpace (Field 2)) :=
    iInf_le_of_le 0 (hl 0)
  have hf (X Y : Field 2 → ℝ) (hx : AEStronglyMeasurable[info U] X μ.toMeasure)
      (hy : AEStronglyMeasurable[info V] Y μ.toMeasure)
      (hX : MemLp X 2 μ.toMeasure) (hY : MemLp Y 2 μ.toMeasure) :
      μ.toMeasure[X * Y | ⨅ n, w n] =ᵐ[μ.toMeasure]
        μ.toMeasure[X | ⨅ n, w n] * μ.toMeasure[Y | ⨅ n, w n] := by
    have hP := ha.reading (info_le U) hx hX
    have hQ := hb.reading (info_le V) hy hY
    exact limit_pair hl (iInf_le w) hP hQ (projected hP (Reverse.square hm hl hX))
      (projected hQ (Reverse.square hm hl hY)) fun n =>
        hs n _ _ stronglyMeasurable_condExp.measurable stronglyMeasurable_condExp.measurable
          (hP.varying n) (hQ.varying n)
  refine ⟨hj,hf,fun X hX => ⟨fun hx => ⟨?_,?_⟩,fun hx => common hj hX
    (hf X X hx.1 hx.2 hX hX)⟩⟩
  · exact hc.recover (fun _ => info_le _) (fun n => iInf_le_of_le n (info_mono (hC n))) hx hX
  exact hd.recover (fun _ => info_le _) (fun n => iInf_le_of_le n (info_mono (hD n))) hx hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
