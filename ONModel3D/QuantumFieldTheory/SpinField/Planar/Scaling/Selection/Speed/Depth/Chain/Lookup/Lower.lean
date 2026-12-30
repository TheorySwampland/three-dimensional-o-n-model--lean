module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Support

/-! A common positive alphabet floor holds for all finite depths of
the physical report and for fixed laws of its channel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical MeasureTheory NonGaussian Reference
open Recovery.Letter Recovery.Layer.Match
open Meet.Restart (boxUnit)
open Meet.Restart.Tagged (reader)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (h : Tag.Fits ν ε f R e d) (ψ : RealTest) (ξ : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    {U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {B H χ : ℝ}

theorem common_lower (hU : Approximation (Normalize.table J t (Tag.channel e R ξ)) B H χ U) :
    let K := Lookup.channel ψ f g m z U
    ∃ κ > (0 : ℝ),
      (∀ L n, Reference.Lower (letters hν S h ψ ξ g m z t U L n) κ) ∧
      (∀ q : Letters (A × Tag.Bits), K.push q = q → Reference.Lower q κ) := by
  intro K
  obtain ⟨κ₀, hκ₀, hmass⟩ := Tag.channel_lower e R ξ
  obtain ⟨κ₁, hκ₁, hu⟩ := Symmetry.uniform hU ψ f g
  let κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  have hbase (μ : FieldLaw 2) : Reference.Lower ((reader h ψ ξ).sensor.draw μ) κ :=
    (reader h ψ ξ).sensor.lower μ hκ.le (fun _ _ a => (min_le_left _ _).trans (hmass _ a))
  have hpush (q : Letters (A × Tag.Bits)) : Reference.Lower (K.push q) κ :=
    K.lower q hκ.le (fun w a => (min_le_right _ _).trans (hu m z w a))
  refine ⟨κ, hκ, ?_, fun q hq => hq ▸ hpush q⟩
  intro L n
  cases n with
  | zero => exact hbase _
  | succ n =>
    rw [letters, run]
    split
    · exact hpush _
    · exact hbase _

theorem positive (hU : Approximation (Normalize.table J t (Tag.channel e R ξ)) B H χ U)
    (L n : ℕ) (B : Finset Site) (x : ↥B → A × Tag.Bits) :
    0 < entries (letters hν S h ψ ξ g m z t U L n) B x := by
  obtain ⟨κ, hκ, hl, _⟩ := common_lower hν S h ψ ξ g m z t hU
  exact (pow_pos hκ _).trans_le ((hl L n).entries B x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
