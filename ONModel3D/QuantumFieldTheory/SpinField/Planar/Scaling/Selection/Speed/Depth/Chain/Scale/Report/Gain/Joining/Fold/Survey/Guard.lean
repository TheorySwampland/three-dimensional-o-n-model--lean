module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Keep the physical collar and all shell tests when restricting to a subfilter and shortening the measurement window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {l L : Filter ℕ} {T T' j : ℕ → ℕ}
    {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A]
    {m : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}
    {z : ℕ → ℤ → Letters A}

theorem Collar.Guarded.narrow (h : Collar.Guarded ν ε hc l T z)
    (hl : L ≤ l) (hn : ∀ᶠ s in L, T' s ≤ T s) : Collar.Guarded ν ε hc L T' z := by
  intro B
  filter_upwards [(h B).filter_mono hl,hn] with s hs ht i hi t ht'
  exact hs i (hi.trans (Nat.mul_le_mul_left _ ht)) t (ht'.trans (Nat.mul_le_mul_left _ ht))

variable [Nonempty A] {hν : IsFreeBoundaryState betaChi ν}

theorem Collar.Guarded.screened (h : Collar.Guarded ν ε hc l T z)
    (hε : ε ≤ (Collar.guard hν Current.bounded_twist).choose)
    (hz : ∀ s i, Homogeneous (z s i))
    (hl : L ≤ l) (hj : Tendsto j L atTop) (ht : Track.Long L j T) :
    Track.Screened K L j z := by
  obtain ⟨B,hB,c,hc₀,hg⟩ := (Collar.guard hν Current.bounded_twist).choose_spec.2
  exact Track.real hc (hg ε hε) hB hc₀ (h.narrow hl (.of_forall fun _ => le_rfl)) hz hj ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
