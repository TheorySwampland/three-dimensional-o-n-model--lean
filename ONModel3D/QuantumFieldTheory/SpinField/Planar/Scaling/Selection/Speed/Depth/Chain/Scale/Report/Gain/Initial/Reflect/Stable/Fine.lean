module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stable.Triple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Hole

/-! The projected fine alarm and the fine outer ring under a stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open Finset Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [MeasurableSpace A]
    {f g j a : (Site → A) → ℝ} {r l n s t m : ℕ} {x y z : Site}
    {p q : Letters A} {d c J U V : ℝ}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {M : ℕ} {κ : ℝ} (T : Site → Word A M → Law A)

/-- The common rule transports each local mean. -/
def Carries (p q : Letters A) : Prop :=
  ∀ {W : Finset Site} {f : (Site → A) → ℝ}, Reads W f →
    expect p (Lift.along T f) = expect q f

theorem Separated.fine_ring (h : Separated p d c J) (he : Carries T p q)
    (hf : Reads (box (4*l)) f) (hg : Reads (box n \ box t) g)
    (hl : 0 < l) (ht : (width M:ℝ)*(8*l) ≤ d^c*t) :
    expect p (Lift.along T f*g) ≤ 2*expect q f*expect p g + d^J := by
  have hread := Lift.reads T hf
  rw [Lift.region_box] at hread
  rw [← he hf]
  apply h.ring hread hg
  have h₁ : Recovery.Layer.Band.Tree.combine (4*l) M + 1 ≤ width M*(8*l) :=
    (Lift.combine_le M (by omega : 4*l < 4*l+1)).trans_lt
      ((Nat.mul_lt_mul_left (width_pos _)).mpr (by omega))
  refine le_trans ?_ ht
  exact_mod_cast h₁

/-- Omit one parent width around the fine alarm. At most twenty-seven
terminal letters incur a price. -/
theorem Separated.fine (h : Separated p d c J) (he : Carries T p q)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hT : ∀ i y b, κ ≤ (T i y).mass b)
    (hf : Reads (box (4*l)) f) (ha : Reads (moveBox z (box r)) a)
    (hv : (r:ℝ)+1 ≤ d^c * width M) :
    expect p (Lift.along T f * a) ≤
      2*expect p a*((κ⁻¹)^27*expect q f) + d^J := by
  let O := moveBox z (box (width M))
  have hF := Lift.reads T hf
  have hG := Lift.projection hF O
  have hfee := Lift.projected_mean T hf hk hk' hT (Lift.affected
    (V := box (4*l)) (z := z) (t := width M) (.inl le_rfl)) p
  rw [Lift.nearby_card,he hf] at hfee
  have h₁ := h.test ha hG Finset.disjoint_sdiff.symm hv
  rw [mul_comm (Lift.along T f)]
  refine ((ha.mul hF).expect_le (ha.mul hG) p (fun w => ?_)).trans
    (h₁.trans (add_le_add ?_ le_rfl))
  · exact mul_le_mul_of_nonneg_left (Lift.le_projected hF O w) (ha.pos w)
  · exact mul_le_mul_of_nonneg_left hfee (mul_nonneg zero_le_two (ha.expect_nonneg p))

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
