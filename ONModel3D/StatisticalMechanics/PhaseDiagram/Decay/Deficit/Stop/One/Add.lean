module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Term

/-! The actual old readings and reported coefficients have the specified insertion
identities. No coefficient is evaluated after the common stop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T}

namespace Column

variable (B : Column S V)

/-- The coefficient of the correction coming from the extra signal. -/
def reaction (d : ℕ) (ξ : Record K) (k : Fin K) (x : Fin d → V) : ℝ :=
  Low.upTo (S.time ξ) k (Pair.atom d (T.responses B.Q k ξ (B.v k ξ)) x)

/-- A low insertion into the noise. -/
def correction (d : ℕ) : Stream K V := fun ξ k a _ =>
  Low.upTo (S.time ξ) k (Pair.single d (T.responses B.Q k ξ (B.v k ξ))
    (T.readForm B.Q B.F k ξ) a (Walk.blank V))

theorem adds_linear (d : ℕ) (k : Fin K) (ξ : Record K) (hk : k.val < S.time ξ) :
    Lift.Adds (S.reported B.Q d ξ k) (B.raised ξ k) (B.linear d ξ k) := by
  rw [S.reported_live hk]
  have h := Lift.adds_single (T.natural_reports B.Q k ξ)
    (T.natural_raisedGlow B.Q B.F k ξ) d (fun _ : Unit => Walk.blank V) (fun _ => 1)
  unfold raised linear
  simpa only [one_mul,Low.upTo_of_lt hk] using h

theorem adds_double (d : ℕ) (k : Fin K) (ξ : Record K) (hk : k.val < S.time ξ) :
    Lift.Adds (Lift.square (S.reported B.Q d ξ k)) (B.input ξ k) (B.double d ξ k) := by
  rw [S.reported_live hk]
  have h := Lift.adds_twin (T.natural_reports B.Q k ξ)
    (T.natural_read B.Q B.F k.val ξ) d (fun _ : Unit => Walk.blank V) (fun _ => 1)
  unfold input double Lift.square
  simpa only [one_mul,Low.upTo_of_lt hk,ite_eq_left hk,T.read_blank B.hQ B.hF] using h

theorem adds_cubic (k : Fin K) (ξ : Record K) :
    Lift.Adds (S.reported B.Q 3 ξ k) (B.input ξ k) (B.cubic ξ k) := by
  by_cases hk : k.val < S.time ξ
  · rw [S.reported_live hk]
    have h := Lift.adds_single (T.natural_reports B.Q k ξ)
      (T.natural_read B.Q B.F k.val ξ) 3 (fun _ : Unit => Walk.blank V) (fun _ => 1)
    unfold input cubic
    simpa only [one_mul,Low.upTo_of_lt hk,ite_eq_left hk,T.read_blank B.hQ B.hF] using h
  · simp [Lift.Adds,cubic,input,Low.upTo,hk]

theorem adds_correction (d : ℕ) (k : Fin K) (ξ : Record K) :
    Lift.Adds (B.reaction d ξ k) (B.input ξ k) (B.correction d ξ k) := by
  by_cases hk : k.val < S.time ξ
  · have h := Lift.adds_single (T.natural_responses B.Q k ξ (B.v k ξ))
      (T.natural_read B.Q B.F k.val ξ) d (fun _ : Unit => Walk.blank V) (fun _ => 1)
    unfold reaction input correction
    simpa only [one_mul,Low.upTo_of_lt hk,ite_eq_left hk,T.read_blank B.hQ B.hF] using h
  · simp [Lift.Adds,correction,input,Low.upTo,hk]

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
