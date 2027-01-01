module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Measurable
import Mathlib.Tactic.NormNum

/-! A single integrable bound controls all parameter values for each compact test, including at collisions almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open QFTInfra.Foundation (Point Config)
open MeasureTheory Finset
open Slot (shrinkBy)
open Letter.Period.Magnetic.Initial (Layout Good Admissible good)
open Letter.Period.Magnetic.Packing (Points)

variable {n : ℕ} {q R d : ℝ} {b : Spacing} {p : ℤ}
    (L : Initial.Layout F R q) (c : Fin n → Fin 2)

set_option maxHeartbeats 1500000 in
theorem dominate (hd : Admissible F η d)
    {f : Config 2 n → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ H : Config 2 n → ℝ, Integrable H ∧ ∀ ξ, y.PricedAt d ξ →
      AEStronglyMeasurable (fun x => y.kernel ξ n c x * f x) ∧
      ∀ᵐ x : Config 2 n, ‖y.kernel ξ n c x * f x‖ ≤ H x := by
  obtain ⟨L⟩ := Initial.layout (F := F) (u := 1/4) (q := 1/8)
    ((by norm_num : (1:ℝ) ≤ 4096).trans y.fit.protect) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b,hb,⟨p,hp⟩,hI,hx⟩ := L.majorant_local η c hd hs.isCompact
  obtain ⟨C,hC⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuousOn
  let V := fun x : Config 2 n => L.majorant η c d (b.val⁻¹ • x)
  let A := max 1 (‖o‖+1)
  have ha : 0 ≤ A := zero_le_one.trans (le_max_left ..)
  have hv (x) : 0 ≤ V x := L.majorant_nonneg η c _
  refine ⟨fun x => A * V x * max C 0,(hI.const_mul A).mul_const (max C 0),?_⟩
  intro ξ hr
  constructor
  · refine ((y.measurable_reweighted L c b ξ).mul hf.measurable).aestronglyMeasurable.congr ?_
    filter_upwards [hx] with x h
    by_cases he : f x = 0
    · simp only [Pi.mul_apply,he,mul_zero]
    obtain ⟨hi,hg⟩ := h (subset_tsupport f he)
    exact congrArg (· * f x) (y.reweighted L c hr hp hg hi)
  filter_upwards [hx] with x h
  by_cases he : f x = 0
  · rw [he,mul_zero,norm_zero]
    exact mul_nonneg (mul_nonneg ha (hv x)) (le_max_right ..)
  have h₀ := subset_tsupport f he
  obtain ⟨hi,hg⟩ := h h₀
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (y.reweighted_bound L c hr hp hb hg hi)
    ((hC x h₀).trans (le_max_left ..)) (norm_nonneg _) (mul_nonneg ha (hv x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
