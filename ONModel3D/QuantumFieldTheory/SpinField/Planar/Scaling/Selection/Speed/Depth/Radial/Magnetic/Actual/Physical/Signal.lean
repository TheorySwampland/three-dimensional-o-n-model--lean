module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Symmetry

/-! Each measured column is already fixed on the moving law. Its
spin representative is even and its sensor is covariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference NonGaussian Critical
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects symmetric_reported)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement chain)
open Selection.Letter.Packet.Field (Model)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m n a : ℕ} {ν : ProbabilityMeasure Ω}
    {Q : FieldLaw 2} {Δ : ℝ} {q : ℕ → Letters A}
    {v : Model Q Δ m A} {Y : Measurement I ν v.K v.U.letter q} {e : Record I q a}

theorem respects (v : Model Q Δ m A) : Respects v.U.letter v.K := by
  intro g x i b
  simpa only [v.sites] using v.U.rule g x i b

theorem pattern {p : Letters A} (v : Model Q Δ m A) (h : Symmetric v.U.letter p)
    (g : Group3) (r : ℕ) (x : Word A r) :
    Spin.carryWord v.U.letter g r x = v.U.pattern g⁻¹ r x := by
  rw [← h.pattern (respects v)]
  funext i
  refine congrArg (fun j => (v.U.letter g⁻¹).symm (x j)) (Subtype.ext ?_)
  exact congrArg (fun u : Equiv.Perm Site => u i.val) (v.sites g⁻¹).symm

theorem Genuine.symmetric (hν : IsFreeBoundaryState betaChi ν)
    (he : Genuine Y n e) (j : ℕ) : Symmetric v.U.letter (chain q a j) := by
  obtain ⟨_,_,g,_⟩ := he.active
  exact symmetric_reported hν (g.reported (j+1)) (g.covariant (j+1))

theorem Genuine.column (hν : IsFreeBoundaryState betaChi ν)
    (he : Genuine Y n e) (j : ℕ) (hj : j < n) (x : I → ℝ) :
    Fixed (he.symmetric hν j) (respects v) (e.data.Λ (j+1) x) := by
  obtain ⟨_,_,g,_⟩ := he.active
  intro b
  refine Spin.box_ext (g.reported (j+1)).entries_pos (.of_forall fun r y => ?_)
  refine (rotate_inner (he.symmetric hν j) (respects v) b r y (e.data.Λ (j+1) x)).trans ?_
  rw [pattern v (he.symmetric hν j)]
  exact Spin.Signal.turned_word v hν (he.recorded.reads j hj x)
    (Spin.Signal.spread_even hν (Y.even _ _) (width_pos _) _) (g.covariant (j+1)) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
