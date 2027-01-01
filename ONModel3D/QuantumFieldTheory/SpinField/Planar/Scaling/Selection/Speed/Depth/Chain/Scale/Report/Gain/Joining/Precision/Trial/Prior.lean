module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Signed

/-! The partially exposed entry pairs the observed word and
the outer prices on the same field. Private draws factor only
after conditioning on that field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart

open Filter Reference MeasureTheory
open Finset hiding expect
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive weight)
open scoped Classical

variable {B Ω : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] [MeasurableSpace Ω] {m N : ℕ}
    {V : Finset Site} {T : Tilt (Word B m)} {s : ℝ}
    {P : Sensor Ω (Word B m)} {μ : ProbabilityMeasure Ω}

open Meet.Reading (event)

omit [Fintype B] [Nonempty B] [MeasurableSingletonClass B] in
theorem outside_support (T : Tilt (Word B m)) (s : ℝ) (V : Finset Site) :
    DependsOn (outside T s V) (↑(T.zone \ V) : Set Site) :=
  fun _ _ h => prod_congr rfl fun z hz => by rw [h z hz]

omit [Fintype B] [Nonempty B] [MeasurableSingletonClass B] in
theorem cell_split (T : Tilt (Word B m)) (s : ℝ) (x : ↥V → Word B m) :
    cell T s V x = (event V x).indicator (fun _ => (1:ℝ)) * outside T s V := by
  funext w
  rw [cell,Pi.mul_apply,Set.indicator]
  have he : w ∈ event V x ↔ V.restrict w = x := Iff.rfl
  simp [he,ite_mul]

theorem prior (he : T.base = P.draw μ) (x : ↥V → Word B m) :
    exposed T s V x =
      ∫ ω, (∏ z : ↥V, (P.read ω z.val).mass (x z)) *
        Joining.value P (outside T s V) ω ∂μ.toMeasure := by
  have hd : Disjoint V (T.zone \ V) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  rw [exposed,he,cell_split,Translation.signed_pair P μ (Carrier.Spin.event_depends V x)
    (outside_support T s V) hd]
  refine integral_congr_ae (.of_forall fun ω => congrArg (· * Joining.value P (outside T s V) ω) ?_)
  have hh (w : Site → Word B m) : (event V x).indicator (fun _ => (1:ℝ)) w =
      (fun y => if y = x then (1:ℝ) else 0) (V.restrict w) := by
    rw [Set.indicator]
    have h : w ∈ event V x ↔ V.restrict w = x := Iff.rfl
    simp only [h]
  rw [Joining.value,expect_word (F := fun y => if y = x then (1:ℝ) else 0) hh]
  simp [Meet.Mixing.mean,sample_entries]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
