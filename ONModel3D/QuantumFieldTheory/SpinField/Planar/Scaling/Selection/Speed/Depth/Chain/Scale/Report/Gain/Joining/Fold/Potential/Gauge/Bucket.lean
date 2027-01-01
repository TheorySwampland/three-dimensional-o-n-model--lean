module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Gauge.Carry

/-! Group the primitive outputs with the same coarse translation, retaining a single decay rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical


open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Taylor (table)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Actual.Update.Ring
open Real (exp)
local notation "Ω" => SpinConfiguration 2


namespace Gauge

open Actual.Update
open Actual.Ancestor.Marginal.Trim (stem stem_cut bud_read)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Layer.Band.Tree (grouped)
local notation "τ" => StatisticalMechanics.move
variable {A U : Type} {m N s d k : ℕ} {u : Site} {P : Precision}
    {δ D c C ρ : ℝ} {ν : ProbabilityMeasure Ω}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) {H V : Layers A}


open Meet.Restart.Layer (turn)

def collect (v w : ↥(box 1)) (B : ↥(box m) → Layers A) : Layers A :=
  ∑ i with carry v i = w, B (turn m v.val i)

variable {B : ↥(box m) → Layers A}

theorem collect_price (v w : ↥(box 1)) (hk : 1 ≤ k)
    (h : ∀ i, Decays z k c C (B i)) :
    Decays z k c ((box m).card*C) (collect v w B) := by
  have h₁ : 0 ≤ C := (h ⟨0,Critical.mem_box_norm.mpr (by simp)⟩).nonneg
  have h₂ : (univ.filter fun i : ↥(box m) => carry v i = w).card ≤ (box m).card :=
    (card_le_univ _).trans_eq (Fintype.card_coe _)
  refine (Decays.sum (S := univ.filter fun i : ↥(box m) => carry v i = w)
    (fun i _ => h (turn m v.val i)) hk).mono le_rfl le_rfl ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) h₁

theorem collect_eq (hh : Homogeneous z) (v : ↥(box 1)) (hk : 1 ≤ k) (hc : 0 < c)
    (h : ∀ i, Decays z (2*k) c C (B i)) :
    gradient hh v (fun i => summed z (B i)) =
      ∑ w : ↥(box 1), (translate hh w.val (summed z (collect v w B)) - summed z (collect v w B)) := by
  have ht (w : ↥(box 1)) :
      summed z (collect v w B) = ∑ i with carry v i = w, summed z (B (turn m v.val i)) :=
    summed_sum (fun i _ => h (turn m v.val i)) hc hk
  unfold gradient
  rw [← sum_fiberwise (s := univ) (g := carry (m := m) v)]
  refine sum_congr rfl fun w _ => ?_
  rw [ht,map_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem shift_sum (hh : Homogeneous z) (hk : 1 ≤ k) (hc : 0 < c)
    (B : ↥(box 1) → ↥(box m) → Layers A) (h : ∀ v i, Decays z (2*k) c C (B v i))
    (a : ℝ) :
    Couple.Shifts hh (2*k) c ((box 1).card*((box m).card*C))
      (a • (Hilbert.tests z).one + ∑ v, gradient hh v (fun i => summed z (B v i))) := by
  have ht (v w : ↥(box 1)) := collect_price v w (by omega : 1 ≤ 2*k) (h v)
  refine ⟨a,fun w => ∑ v, collect v w (B v),fun w => ?_,?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using
      Decays.sum (S := univ) (fun v _ => ht v w) (by omega)
  have he (w : ↥(box 1)) :
      summed z (∑ v, collect v w (B v)) = ∑ v, summed z (collect v w (B v)) :=
    summed_sum (fun v _ => ht v w) hc hk
  simp only [fun v => collect_eq hh v hk hc (h v),he,map_sum,← sum_sub_distrib]
  rw [sum_comm]

end Gauge


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
