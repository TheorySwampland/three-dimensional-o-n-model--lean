module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Alphabet

/-! Measure each assignment with a common physical density and charge the same mark exponent. The sum is the exact closed reading, and the empty graph gives the original field alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (Guard response project views CylinderBound bounded_project)
variable {m : Mesh ν S p Q 1} {Y : Field 2 → ℝ} {μ : FieldLaw 2}
    {T : Table} {v : Field 2 → ℝ} {U : Set (Point 2)} {M N : ℝ}

open Acceleration.Support (Fiber)
open Mobius.Table (diagram Sound)
variable {u r : ℝ} {V : Finset Site} {Φ : Flow.Frame κ} {w : Fiber Φ u r V}


open Zoom (signedMass bareCost Watches Signed raw)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Frontier.Letter.Pairing (complexity)
open UniqueCFT.Report (Law)
variable {α c : ℝ} {I : Finset Site} {Z : Type} [Fintype Z]
    {P : Reference.Sensor (Field 2) Z} {f : (↥I → Z) → ℝ}

def Reads (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q 1)
    (Δ : ℝ) (k : Kit κ) (B D H q : ℝ) (O : Set (Point 2))
    (P : Reference.Sensor (Field 2) Z) (α : ℝ) (w : Flow.Family) (f : (↥I → Z) → ℝ) : Prop :=
  ∃ v, MeasuredAt hν m Δ k B D H q O (data w) v ∧
    ∀ x, f x = α ^ Flow.count w.2 * signedMass P (normalizedLaw Q) I v x

theorem readings [Nonempty Z] (hs : Sound (normalizedKernel Q) Δ k Φ.protect Φ.ratio.val)
    (h : Estimate hν S p Q Δ k Φ.protect Φ.ratio.val D H q)
    (hS : IsRawField S) (hp : p ≠ 0) (m : Mesh ν S p Q 1)
    (ht : Tendsto (fun n => law ν S (axialUnit hν) (m.spacing n)) atTop (𝓝 (normalizedLaw Q)))
    (ho : Watches P I O) (α u r : ℝ) (V : Finset Site) :
    ∃ f : Fiber Φ u r V → (↥I → Z) → ℝ, (∀ x, Measurable fun w => f w x) ∧
      ∀ w, Reads hν m Δ k Φ.ratio.val D H q O P α w.val (f w) := by
  let Y := fun (x : ↥I → Z) (ω : Field 2) =>
    (Law.array (fun i : ↥I => P.read ω i.val)).mass x
  have hm (x) : Measurable[info O] (Y x) := by
    let : MeasurableSpace (Field 2) := info O
    exact Finset.measurable_fun_prod _ fun i _ => ho i.val i.property (x i)
  have hb (x) (ω) : |Y x ω| ≤ 1 := by
    rw [abs_of_nonneg (Law.positive ..).le]
    exact Law.le_one ..
  obtain ⟨v,hv,hi⟩ := choose (Φ := Φ) hs h hS hp m ht O u r V Y hm hb
  exact ⟨fun w x => α ^ Flow.count w.val.2 * signedMass P (normalizedLaw Q) I (v w) x,
    fun x => ((Calibration.High.measurable_marks α).comp measurable_subtypeVal).mul (hi x),
    fun w => ⟨v w,hv w,fun _ => rfl⟩⟩

variable {w₀ : Flow.Family}

theorem Reads.total (h : Reads hν m Δ k B D H q O P α w₀ f) :
    ∑ x, f x = α ^ Flow.count w₀.2 * Flow.plot (normalizedKernel Q) Δ k B w₀ := by
  obtain ⟨v,hv,he⟩ := h
  rw [funext he,← Finset.mul_sum]
  have hi := Zoom.signed_trial P (V := I) (hv.memLp.integrable one_le_two) (fun _ => 1)
  simp only [Law.mean_const,one_mul,mul_one] at hi
  exact congrArg _ (hi.symm.trans hv.2.2.2.1)

theorem Reads.origin (h : Reads hν m Δ k B D H q O P α w₀ f) (hw : w₀ = empty)
    (hm : Table.value (normalizedKernel Q) 1 = 1) (x : ↥I → Z) :
    f x = signedMass P (normalizedLaw Q) I 1 x := by
  subst w₀
  obtain ⟨v,hv,he⟩ := h
  have hc : Flow.count empty.2 = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hd : ∀ ω, |v ω| ≤ 1 := by
    have hh := hv.2.1
    rw [Flow.endpoints_form,Flow.marks_form] at hh
    change ∀ ω, |v ω| ≤ D ^ empty.1 * H ^ Flow.count empty.2 at hh
    rw [hc,show D ^ empty.1 = 1 from pow_zero _,
      pow_zero,mul_one] at hh
    exact hh
  have hm' : Flow.plot (normalizedKernel Q) Δ k B empty = 1 := by
    rw [← Flow.reference_eq (A := 1) (w := empty) (fun {i} => Fin.elim0 i)]
    exact Flow.reference_empty hm rfl
  have ht : (∫ ω, v ω ∂(normalizedLaw Q).toMeasure) = 1 := hv.2.2.2.1.trans hm'
  have h₁ : Integrable (1 : Field 2 → ℝ) (normalizedLaw Q).toMeasure := integrable_const _
  have hi := hv.memLp.integrable one_le_two
  have hn : 0 ≤ᵐ[(normalizedLaw Q).toMeasure] (1 : Field 2 → ℝ) - v :=
    .of_forall fun ω => sub_nonneg.mpr ((le_abs_self _).trans (hd ω))
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn (h₁.sub hi)).mp (by
    refine (integral_sub h₁ hi).trans ?_
    simp only [Pi.one_apply,integral_const,probReal_univ,one_smul,ht,sub_self])
  rw [he,hc,pow_zero,one_mul]
  refine integral_congr_ae ?_
  filter_upwards [hh] with ω hω
  change 1 - v ω = 0 at hω
  rw [← sub_eq_zero.mp hω]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
