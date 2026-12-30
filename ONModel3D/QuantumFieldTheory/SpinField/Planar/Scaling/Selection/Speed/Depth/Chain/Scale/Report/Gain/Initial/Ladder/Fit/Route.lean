module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Trail
import Mathlib.Tactic.Linarith

/-! Extract the same trail for every admissible fine
reader. The observations made from tags cover all intermediate
widths and precede the choice of the total number of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory Filter StatisticalMechanics NonGaussian Critical
open Recovery.Letter
open Piece (Row Heights Index)
open Quantize (Plan)
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Layer.Match
open Ladder.Cross (Layout)
open Degrade (span Alphabet)
open Lookup.Single (Near)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r n N j k l : ℕ}
    {ε η δ d m b a Δ ξ τ : ℝ} {X : Layout ν δ q r m} {e u v : Tag.Gain}
    {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {S : Plan H (volume : Measure (Heights q))}
    {f : Row q r → RealTest} {R : Piece.Vector q r → Law (Alphabet S r)}
    {Φ : LatticeFamily} {ψ : RealTest}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Ladder.Path (Bridge)
open Recovery.Layer.Match.Stair (multiplier Marked)

def Surveyed (ν : ProbabilityMeasure (SpinConfiguration 2)) (q r n : ℕ) (Δ a : ℝ)
    (ψ : RealTest) (e : Tag.Gain) (ξ τ : ℝ) : Prop :=
  ∀ᶠ l : ℕ in atTop, ∀ {A : Type} [Fintype A] {P : Sensor (A × Tag.Bits) 0 l},
    Marked ν ψ e.val ξ τ P Tag.mark (Tag.average P) →
    ∀ j, Scales ν Δ e.val (span n j) l →
      ∀ k ≤ j, Survey.Tracks ν q r (span n k) Δ a e.val P

def Calm {A : Type} [Fintype A] (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ d : ℝ) (n : ℕ) (K : Word A n → Law A) : Prop :=
  ∀ {l : ℕ} (P : Sensor A 0 l), 1 ≤ l → |multiplier ν n l ((width n:ℝ)^Δ)| ≤ 2 →
    Survey.Quiet d (grouped P n) K

private theorem scale_bound {z : ℝ} (h : |z-1| ≤ e.val) : |z| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,e.lt]

variable [Nonempty (Alphabet S r)]
    {K : Word (Alphabet S r × Tag.Bits) (span (span 1 N) j) → Law (Alphabet S r × Tag.Bits)}

set_option synthInstance.maxSize 1024 in
theorem Setup.passage (h : Setup X S N e u ε d b f R) (hν : IsFreeBoundaryState betaChi ν)
    (hΦ : IsRawField Φ) (hψ : Stair.Interior ψ) (hΔ : Δ < 3/4)
    (hη : δ ≤ η/2) (hτ : τ ≤ b) (hj : X.wide.depth + X.top.W.start ≤ j)
    (hs : Surveyed ν q r (span 1 N) Δ a ψ e ξ τ)
    (hq : Calm ν Δ (X.root.δ/2) (span (span 1 N) j) K) :
    Passage h.fitted ψ Δ ξ η e.val τ (span (span 1 N) j) K := by
  obtain ⟨U,T,v,ht⟩ := tagged hν h.budget Δ a (span 1 N) j
  let M := span (span 1 N) j
  let V := markers (T.power (Index q)) hΔ v r (span 1 N) m a
  let W := words S hΔ u r
  let C (l : ℕ) (P : Sensor (Alphabet S r × Tag.Bits) 0 l) :=
    X.D.test.N ≤ l ∧ Cell.Aligned q r l ∧ Scales ν Δ e.val M l ∧
    Sample ν S m b f R l ∧ Sample ν S m b f R (combine M l) ∧
    Survey.Quiet (X.root.δ/2) (grouped P M) K ∧
    Near b P (Tag.ideal ν ψ f R h.fitted.continuous e ξ l) ∧
    Near b (Path.row P K) (Tag.ideal ν ψ f R h.fitted.continuous e ξ (combine M l)) ∧
    ∀ k ≤ j, Survey.Tracks ν q r (span (span 1 N) k) Δ a e.val P
  have hc : ∀ l (P : Sensor (Alphabet S r × Tag.Bits) 0 l), C l P →
      Bridge X S (T.power (Index q)) N j K (V.projected Prod.snd) (W.projected Prod.fst) P := by
    rintro l P ⟨hl,ha,hz,hi,ho,hc,hp,hk,hr⟩
    exact h.bridge hν hΦ hψ hΔ ht hl ha hz hi ho hc hp hk hr
  obtain ⟨Z,_,_,_,_,H,w,hw⟩ := Path.assemble hν h.fine.ready ht.ready h.gap hj hc
  refine ⟨Z,_,_,_,_,H,w,?_⟩
  have hm : Tendsto (combine M) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop X.D.test.N,
    h.samples.sampled,hm.eventually h.samples.sampled,hs] with l hl hl' hi ho hr P ha hz ht' hp hk
  exact start hη (hw l P ⟨hl',ha,hz,hi,ho,hq P hl (scale_bound (hz M le_rfl)),
    Near.mono hp hτ,Near.mono hk hτ,hr ht' j hz⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
