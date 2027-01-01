module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Choices

/-! Pay for each selected support with its true weight before taking the sum over choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Register (Packet size constant)
open Draw (Marked Mark output price price_nonneg)
open Cluster (Budget)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n : ℕ} {y : Site}
    {X Y : Finset Site} {D : Finset (Finset Site)}
    {S : Finset Marked} {w : Marked → ℝ}

theorem remainder (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (h : ∀ p ∈ S, Draw.Cluster m H p.2 ∧ output m p.2 = Y)
    (hb : Budget (constant m H) C ε q) (ht : 0 ≤ t) (hs : q^6*t ≤ 1)
    (hw : ∀ p ∈ S, w p ≤ Cluster.price q C (size p.1) p.1.card * t^(Fast.order p.1)) :
    (q^2)^(Y.card-1) * ∑ p ∈ S, Draw.price p.1 * w p ≤ ε*t := by
  rw [mul_sum]
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    exact mul_nonneg hb.target.le ht
  obtain ⟨p,hp⟩ := he
  obtain ⟨y,hy⟩ := (h p hp).1.2.1
  rw [(h p hp).2] at hy
  refine packet_sum (y := y) (fun i hi =>
    ⟨(h i hi).1,by rw [(h i hi).2]; exact hy⟩) hb ht ?_
  intro i hi
  rw [← (h i hi).2,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (price_nonneg _)
  refine (mul_le_mul_of_nonneg_left (hw i hi) (by positivity)).trans ?_
  exact order_bound (h i hi).1 hH hm hb.one (zero_le_one.trans hb.input) ht hs

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Finset (Finset Site)}

theorem weighted_choices (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (hb : Budget (constant m H) C ε q) (ht : 0 ≤ t) (hs : q^6*t ≤ 1)
    (f : Marked → A → E)
    (hf : ∀ p ∈ Draw.choices m H P Y,
      Activity.size (f p) ≤ Cluster.price q C (size p.1) p.1.card * t^(Fast.order p.1)) :
    Fast.weighted q Y (∑ p ∈ Draw.choices m H P Y, Draw.price p.1 • f p) ≤ ε*t := by
  refine (mul_le_mul_of_nonneg_left (Lift.size_sum _ _) (by positivity :
    0 ≤ (q^2)^(Y.card-1))).trans ?_
  simp only [Activity.size,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (price_nonneg _),← mul_sum]
  exact remainder hH hm (fun p hp => (Draw.mem_choices.mp hp).2) hb ht hs hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
