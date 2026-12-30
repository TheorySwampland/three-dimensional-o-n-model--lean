module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Projection.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Place
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Telescope

/-! Conditional expectation on the outer letters only contracts
the difference from the prescribed finite potential. The resulting
cost is the sum of the two central projection errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate translate_expand)
open Meet.Correction (expand expand_apply)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

theorem mean_error (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hh : Homogeneous p) (hi : i ∈ box n) (hR : b+n ≤ R)
    {F : (Site → A) → Ω → ℝ} (hF : Local b F) {a : ℕ}
    (hw : StatisticalMechanics.move i (box a) ⊆ box R) (V : Hilbert p) :
    (∑ x, entries p (box R) x * |mean P ν R (carry L i F) x -
      fieldAt (canon h.entries_pos V) a i x|) ≤
      ‖V - h.vector F‖ + ‖V - (Hilbert.sample p h.entries_pos).localize (box a) V‖ := by
  let Q := Hilbert.sample p h.entries_pos
  let W := Q.localize (box a) V
  let G := fieldAt (R := R) (canon h.entries_pos V) a i
  have he : (Hilbert.tests p).expand (box R) G = translate hh i W :=
    fieldAt_expand hh h.entries_pos V hw
  have hg : Q.localize (box R) (translate hh i W) = translate hh i W := by
    rw [← he]
    exact Q.localize_expand subset_rfl G
  refine (absolute_expand h.entries_pos (mean P ν R (carry L i F)) G).trans ?_
  rw [← h.localize_vector ((hF.carry (L := L) hi).mono hR),h.vector_carry hν hh hF,he,← hg,← map_sub]
  refine (localize_norm h _ _).trans ?_
  rw [← map_sub,Feedback.translate_size]
  exact (norm_sub_le_norm_sub_add_norm_sub _ V _).trans_eq
    (congrArg (· + ‖V - W‖) (norm_sub_rev _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
