module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Sheet

/-! Read all assignments of a finite sensor array with the same bounded density. The normalization at the empty drawing forces that density to equal one almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Network MeasureTheory Filter NonGaussian
open Network.Eliminate.Wall (Test Outer)
open Network.Eliminate (low)
open QFTInfra.Foundation (Point)
open Acceleration.Support (Fiber)
open Zoom (signedMass Watches raw Signed bareCost)
open UniqueCFT.Report (Law)
open Recovery.Strong.Magnetic (info)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open scoped Topology Classical

namespace Stage

variable {ν : Collision.State} {Q μ : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ j, κ → Network.Eliminate.Wall.Test j} {G : ℕ → κ → Outer} {R : Spacing} {B : ℕ}
    {hν : IsFreeBoundaryState betaChi ν} {Φ : Flow.Frame κ} {m : Flow.Family → ℝ}
    {a : Stage hν e F G Φ R B m}
    {S : LatticeFamily} {hS : IsRawField S} {z : Spacing → Spacing}
    {O : Set (Point 2)} {u r α c : ℝ} {X V : Finset Site}
    {A : Type} [Fintype A] {P : Reference.Sensor (Field 2) A}
    {w : Fiber Φ u r X} {v : Field 2 → ℝ}

def Reads (a : Stage hν e F G Φ R B m) (hS : IsRawField S) (z : Spacing → Spacing)
    (O : Set (Point 2)) (P : Reference.Sensor (Field 2) A) (μ : FieldLaw 2) (α : ℝ)
    (w : Fiber Φ u r X) (p : (↥V → A) → ℝ) : Prop :=
  ∃ v, Satisfies (a.output hS z O u r X) μ w v ∧
    ∀ x, p x = α ^ Flow.count w.val.2 * signedMass P μ V v x

variable {p : (↥V → A) → ℝ}

theorem sample [Nonempty A] (a : Stage hν e F G Φ R B m) (hS : IsRawField S)
    (ht : Tendsto (fun n => law ν S z (spacing (a.clock n))) atTop (𝓝 μ))
    (ho : Watches P V O) (α u r : ℝ) (X : Finset Site) :
    ∃ p : Fiber Φ u r X → (↥V → A) → ℝ,
      (∀ x, Measurable fun w => p w x) ∧ ∀ w, a.Reads hS z O P μ α w (p w) := by
  let Y := fun (x : ↥V → A) (ω : Field 2) =>
    (Law.array (fun i : ↥V => P.read ω i.val)).mass x
  have hm (x) : Measurable[info O] (Y x) := by
    let : MeasurableSpace (Field 2) := info O
    exact Finset.measurable_fun_prod _ fun i _ => ho i.val i.property (x i)
  have hb (x) (ω) : |Y x ω| ≤ 1 := by
    rw [abs_of_nonneg (Law.positive ..).le]
    exact Law.le_one ..
  obtain ⟨v,hv,hi⟩ := a.choose hS ht O u r X Y hm hb
  exact ⟨fun w x => α ^ Flow.count w.val.2 * signedMass P μ V (v w) x,
    fun x => ((Calibration.High.measurable_marks α).comp measurable_subtypeVal).mul (hi x),
    fun w => ⟨v w,hv w,fun _ => rfl⟩⟩

theorem integrable (hv : Satisfies (a.output hS z O u r X) μ w v) :
    MemLp v 2 μ.toMeasure :=
  MemLp.of_bound hv.1.aestronglyMeasurable (a.coarse w.val)
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hv.2.1 ω))

theorem Reads.total (h : a.Reads hS z O P μ α w p) :
    ∑ x, p x = α ^ Flow.count w.val.2 * m w.val := by
  obtain ⟨v,hv,he⟩ := h
  have hi := (integrable hv).integrable one_le_two
  rw [funext he,← Finset.mul_sum]
  have hm := Zoom.signed_trial P (V := V) hi (fun _ => 1)
  simp only [Law.mean_const,one_mul,mul_one] at hm
  exact congrArg _ (hm.symm.trans hv.2.2.2.1)

theorem Reads.origin (h : a.Reads hS z O P μ α w p) (hw : w.val = empty)
    (hm : m empty = 1) (x : ↥V → A) : p x = signedMass P μ V 1 x := by
  obtain ⟨v,hv,he⟩ := h
  have hc : Flow.count w.val.2 = 0 := by
    rw [hw,Flow.count]
    exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  have hd : a.coarse w.val = 1 := by
    rw [coarse,hc,hw,show a.K ^ empty.1 = 1 from pow_zero _,pow_zero,mul_one]
  have ht : (∫ ω, v ω ∂μ.toMeasure) = 1 := hv.2.2.2.1.trans ((congrArg m hw).trans hm)
  have h₁ : Integrable (1 : Field 2 → ℝ) μ.toMeasure := integrable_const _
  have hi := (integrable hv).integrable one_le_two
  have hn : 0 ≤ᵐ[μ.toMeasure] (1 : Field 2 → ℝ) - v :=
    .of_forall fun ω => sub_nonneg.mpr ((le_abs_self _).trans ((hv.2.1 ω).trans_eq hd))
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn (h₁.sub hi)).mp (by
    refine (integral_sub h₁ hi).trans ?_
    simp only [Pi.one_apply,integral_const,probReal_univ,one_smul,ht,sub_self])
  rw [he,hc,pow_zero,one_mul]
  refine integral_congr_ae ?_
  filter_upwards [hh] with ω hω
  change 1 - v ω = 0 at hω
  rw [← sub_eq_zero.mp hω]
  rfl

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
