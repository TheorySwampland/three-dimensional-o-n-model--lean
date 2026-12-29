module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every late physical report on a moving window has a stable sensor
and a homogeneous law. With one common budget of its potential this
is all that the comparison of two reports asks of each of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Filter MeasureTheory NonGaussian Reference Stress Critical
open Meet (PositiveScale)
open Meet.Restart
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q₀ r m : ℕ} {ψ : RealTest} {f : Piece.Row q₀ r → RealTest}
    {R : Tag.Vector (Piece.Row q₀ r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {l : Filter ℕ} {w : ℕ → ℝ}

/-- One potential with a common exponential budget for every late
report of a fixed physical sequence. -/
def Energetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (freq : ℝ) (g : J → RealTest)
    (m : ℕ) (z t : ℝ) (L k : ℕ) (d₀ D₀ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ v : ∀ r, Word (A × Tag.Bits) r → ℝ,
    Potential (Carrier.homogeneous hν hS h hψ freq g m z t L n) v ∧
    Decays (letters hν S h ψ freq g m z t L n) (2*k) d₀ D₀ v

theorem supplied (u : Rule hν hS h hψ freq δ τ g m z t) (hm : 0 < m) (L h₀ : ℕ)
    (hw : PositiveScale l w) (hr : Reserve l w) (hl : l ≤ atTop)
    {m' : ℕ} (hm' : 0 < m') (D : Detector (A × Tag.Bits) X)
    (p q : ℕ → ℤ → Letters (A × Tag.Bits)) (B : ℝ) {C : ℝ} (hC : 0 < C) {k : ℕ} {d₀ D₀ : ℝ}
    (hpot : Energetic hν hS h hψ freq g m z t L k d₀ D₀) :
    let v := fun n : ℕ => Report.layers (letters hν S h ψ freq g m z t L) (n+h₀)
    ∀ᶠ s in Gain.sample l w m' B, ∀ j : ℤ, (j.natAbs:ℝ) ≤ C*(1-Real.log (price D p q s)) →
      ∀ T : ℕ, (T:ℝ) ≤ C*(1-Real.log (price D p q s)) →
        ∃ f₁, Supplied ν ε k d₀ D₀ T (Variation.shifted v s j) f₁ := by
  classical
  intro v
  let W := B+8*C*(m':ℝ)+h₀
  have ht : Tendsto (fun s : Test w B => s.1.1) (Gain.sample l w m' B) l :=
    tendsto_comap.comp (first l w m' B)
  filter_upwards [ht.eventually (hr.all hw (hpot.filter_mono hl) W),ht.eventually hw.large,
    Variation.sample_window hw hm' D p q B,
    Carrier.shifted_realizes u hm L h₀ hw hr hl hm' D p q B hC]
    with s hs hlarge hwindow hseen j hj T hT
  let a (i : ℕ) := move (s.1.2.val+j+i) (s.1.1+h₀)
  have hhom (i : ℕ) : Homogeneous (Variation.shifted v s j i) :=
    Carrier.homogeneous hν hS h hψ freq g m z t L (a i)
  have hex (i : ℕ) (hi : i < T) : ∃ f₁ : ∀ r, Word (A × Tag.Bits) r → ℝ,
      Potential (hhom i) f₁ ∧ Decays (Variation.shifted v s j i) (2*k) d₀ D₀ f₁ := by
    refine hs (a i) ?_
    have hi' : (i:ℝ) ≤ C*(1-Real.log (price D p q s)) := (Nat.cast_le.mpr hi.le).trans hT
    have hd : Nat.dist s.1.1 (a i) ≤ s.1.2.val.natAbs+j.natAbs+i+h₀ := by
      unfold a move Nat.dist
      omega
    refine (Nat.cast_le.mpr hd).trans ?_
    simp only [Nat.cast_add]
    have hwin := mul_le_mul_of_nonneg_left hwindow (mul_nonneg zero_le_two hC.le)
    have hshift := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) h₀) hlarge
    dsimp only [W]
    linarith only [s.1.2.property,hj,hi',hwin,hshift]
  choose f₁ hf using hex
  refine ⟨fun i => if hi : i < T then f₁ i hi else fun _ _ => 0,hhom,?_,?_,?_⟩
  · intro i hi
    exact hseen j hj i ((Nat.cast_le.mpr hi.le).trans hT)
  · intro i hi
    rw [dite_eq_left hi]
    exact (hf i hi).1
  · intro i hi
    rw [dite_eq_left hi]
    exact (hf i hi).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
end
