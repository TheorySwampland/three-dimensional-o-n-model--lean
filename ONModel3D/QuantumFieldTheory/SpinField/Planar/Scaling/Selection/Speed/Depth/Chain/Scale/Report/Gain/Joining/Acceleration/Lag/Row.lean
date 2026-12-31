module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Residual
import Mathlib.Tactic.Positivity

/-! Keep the low inverse from the full grid action, but
use the delayed graph columns in every actual output row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (price price_pos scale shrinkBy Mass Local Room Placement)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (place measurable_place local_place place_price
  shift translate marks_shift)
open Calibration.High (Panel)
variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {p : Placement F u}
    {h : Room F u η γ} {a n : ℕ}

open Letter.Period.Magnetic.Packing (Grid)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U H : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {δ C b D d P : ℝ} {l k : ℕ}
    {m : Panel h p H U} {L L₀ L₁ : U ≃L[ℝ] U}

local notation "E" => Mass F u

variable {M : ℕ} {K B : ℝ} (w : Collar F u r δ a) (c : Child m (Grid l) b K k)

theorem correct (hm : ∀ x, m.i (L x) = (m.t^(a+n)) (m.i x))
    (hq : ∀ x, m.Q (w.step m l n (m.S x)) = m.Q (c.step (a+n) (m.S x)))
    {T : U →L[ℝ] U}
    (ht : ∀ y, m.Q ((b^3:ℝ)⁻¹ • ∑ i, c.image (a+n) L i (T y)) = y) (y : U) :
    m.Q ((b^3:ℝ)⁻¹ • ∑ i : Grid l, w.image m n L i (T y)) = y := by
  have hc := hq (L.symm (T y))
  rw [distributed (L := L),c.step_low hm,L.apply_symm_apply] at hc
  have hh := ht y
  rw [map_smul] at hh
  rw [map_smul,hc,hh]

theorem inverse (hb : 0 < b) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hm : ∀ x, m.i (L x) = (m.t^(a+n)) (m.i x))
    (hL : ∀ x, ‖L.symm x‖ ≤ C*(m.α*(m.a*γ))^(a+n) * ‖x‖)
    (hs : perturb m K C (a+n) * total k (loss m K) ≤ 1/2)
    (hq : ∀ x, m.Q (w.step m l n (m.S x)) = m.Q (c.step (a+n) (m.S x))) :
    ∃ T : U →L[ℝ] U, (∀ y, m.Q ((b^3:ℝ)⁻¹ • ∑ i : Grid l, w.image m n L i (T y)) = y) ∧
      ‖T‖ ≤ 2*total k (loss m K) := by
  let _ : FiniteDimensional ℝ U := m.finite
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  have ht : 0 ≤ perturb m K C (a+n) := by
    have hg : 0 ≤ m.gain := norm_nonneg _
    have hα := m.split.back.1
    unfold perturb error
    positivity
  obtain ⟨W,hw,hw'⟩ := average hb c.count m.Q (fun i => (c.move i).comp (packet m))
    c.flag c.first c.last c.triangular (show 0 ≤ loss m K by unfold loss; positivity)
      c.packet_le (c.image (a+n) L) ht hs (c.project_le hK hL)
  exact ⟨W,correct w c hm hq hw,hw'⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
