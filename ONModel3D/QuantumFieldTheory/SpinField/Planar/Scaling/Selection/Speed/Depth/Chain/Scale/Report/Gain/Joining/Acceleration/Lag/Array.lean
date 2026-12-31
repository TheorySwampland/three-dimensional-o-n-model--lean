module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Row
import Mathlib.Tactic.Positivity

/-! A single uniform constant controls the delayed array
regardless of its eventual block cardinality. -/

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

def cost (m : Panel h p H U) (a k : ℕ) (K C : ℝ) (L₀ : U ≃L[ℝ] U) :=
  max (expense m K C k) (max (price m a L₀) (gain m a))

theorem array (hb : 0 < b) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hr : ((m.a*γ)⁻¹)^(a+n) = (b^d)⁻¹) (hd : (m.α * (m.a*γ))^(a+n) ≤ b^D)
    (h₀ : ∀ x, m.i (L₀ x) = (m.t^a) (m.i x))
    (h₁ : ∀ x, m.i (L₁ x) = (m.t^n) (m.i x))
    (hm : ∀ x, m.i (L x) = (m.t^(a+n)) (m.i x))
    (hc : ∀ x, ‖L₁.symm x‖ ≤ C*(m.α*(m.a*γ))^n*‖x‖)
    (hL : ∀ x, ‖L.symm x‖ ≤ C*(m.α*(m.a*γ))^(a+n) * ‖x‖)
    (he : error m C n ≤ 1) (hs : perturb m K C (a+n) * total k (loss m K) ≤ 1/2)
    (hq : ∀ x, m.Q (w.step m l n (m.S x)) = m.Q (c.step (a+n) (m.S x))) :
    ∃ z : ArrayData (Grid l) E U (cost m a k K C L₀) b D d, z.J = c.J ∧
      (∀ j, z.Q j = m.Q) ∧ (∀ j, z.S j = m.S) ∧ (∀ j, z.A j = w.step m l n) := by
  obtain ⟨T,ht,hT⟩ := inverse w c hb hK hC hm hL hs hq
  let R := cost m a k K C L₀
  have hmax : cost m a k K C L₀ ≤ R := le_rfl
  unfold cost expense at hmax
  simp only [max_le_iff] at hmax
  rcases hmax with ⟨⟨⟨⟨_,hQ⟩,hS,hJ⟩,⟨_,hW⟩,hB,_⟩,hP,hA⟩
  let row : Row (Grid l) R b D m.Q m.S (w.step m l n) :=
    ⟨c.count,w.image m n L,L,T,fun i => (w.image_bound h₀ h₁ hm hc he i).trans hP,hT.trans hW,
      fun x => (hL x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hB hd (pow_nonneg (mul_nonneg m.split.back.1
          (mul_pos m.positive h.radius).le) _) (hC.trans hB)) (norm_nonneg _)),
      distributed w,ht⟩
  have hu (x : E) (hx : m.Q x = 0) :
      ∃ f : Grid l → E, w.step m l n x = ∑ i, f i ∧ ∀ i, ‖f i‖ ≤ R*(b^d)⁻¹*‖x‖ :=
    ⟨fun i => w.move h i (m.lift n x),w.step_apply x,residual w hb hr hA x hx⟩
  exact ⟨⟨fun _ => m.Q,fun _ => m.S,fun _ => w.step m l n,c.J,
      fun _ => hQ,fun _ => hS,c.base.trans hJ,fun _ => m.project_S,
      c.menu,fun _ => row,fun _ => hu⟩,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
