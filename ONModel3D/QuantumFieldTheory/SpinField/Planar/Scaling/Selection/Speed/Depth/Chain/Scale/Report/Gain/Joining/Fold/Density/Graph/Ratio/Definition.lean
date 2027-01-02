module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit

/-! Read the quotient of two normalized pairs at a common signed time. The exact factor changes the first reference, retaining the physical base table of the unsplit word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

def distance (F : Frame κ) (j : ℕ) (a : ℤ) (m : ℕ) :=
  ⌊F.period^((j:ℤ)+a)*((F.finer m).val*F.ends.unit.val)⌋₊

def weight (F : Frame κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : ℤ) (m : ℕ) :=
  Relay.Positive.divisor mark U s (-(j:ℤ)) x (distance F j a m)

def physical (F : Frame κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (a : ℤ) (m : ℕ) :=
  weight F mark U s j x a 0 * (weight F mark U s j x a m)⁻¹

def factor (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (s n : ℕ) (x : X) (a : ℤ) (m : ℕ) :=
  Read.word o u R p s n x a (F.gaugePair m 0) *
    (Read.word o u R p s n x a (F.gaugePair m 1))⁻¹

def Calibrated (l : Filter ℕ) (w : ℕ → ℝ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)) : Prop :=
  ∀ m k M : ℕ, ∀ B : ℝ, ∀ᶠ D in atTop, ∀ᶠ s in l,
    let j := depth w D s
    ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s → ∀ x : X, ‖x‖ ≤ 1 →
      constantCoeff (weight F mark U s j x a m) ≠ 0 ∧
      ∀ n ≥ k, testNorm k 1 (factor o u R p s n x a m - physical F mark U s j x a m) ≤ w s^M

theorem actual_change (h : constantCoeff (weight F mark U s j x a m) ≠ 0)
    {J : Type} (i : Fin 2) (z : J) :
    physical F mark U s j x a m •
      (fun α : J → A => Exchange.Lift.read mark (weight F mark U s j x a m) i (α z)) =
      fun α => Exchange.Lift.read mark (weight F mark U s j x a 0) i (α z) :=
  point_change h mark i z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
