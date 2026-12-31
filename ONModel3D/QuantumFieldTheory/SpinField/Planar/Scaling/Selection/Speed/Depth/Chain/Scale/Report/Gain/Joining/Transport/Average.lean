module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Group

/-! Transport the discrepancy of the unaveraged outputs through the same finite group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Symmetric Respects average)
open Spin (carryWord)
open Meet.Reading (event measurable_event)

variable {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {Z : Hilbert q} {f : Word A n → ℝ}

theorem average_moment (h : Symmetric β p) (hp : ∀ S x, 0 < entries p S x) (hk : 0 < k)
    {F : Group3 → Word A n → ℝ}
    (hf : ∀ a, Moment (table p hp (box n)) k D (F a)) :
    Moment (table p hp (box n)) k D
      (fun y => (Fintype.card Group3:ℝ)⁻¹ * ∑ a, F a (carryWord β a n y)) := by
  have hr (a : Group3) : Moment (table p hp (box n)) k D
      (fun y => F a (carryWord β a n y)) := by
    refine ⟨(hf a).nonneg,Eq.trans_le ?_ (hf a).bound⟩
    refine Fintype.sum_equiv (carryWord β a n) _ _ fun y => ?_
    exact congrArg (· * |F a (carryWord β a n y)|^k) (h.mass a n y).symm
  have hc : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  have ht := Moment.sum univ (F := fun a y => F a (carryWord β a n y))
    hk (hf 1).nonneg (fun a _ => hr a)
  have ht' := ht.mul (g := fun _ => (Fintype.card Group3:ℝ)⁻¹)
    (inv_pos.mpr hc).le (fun _ => (abs_of_pos (inv_pos.mpr hc)).le)
  rwa [card_univ,inv_mul_cancel_left₀ hc.ne'] at ht'

theorem projected_moment (h : Symmetric β p) (h' : Symmetric β q) (hK : Respects β K)
    (hk : 0 < k) (hv : Moment (table p hp (box n)) k D
      (fun y => reading hp n V y - reading hq n Z y)) :
    Moment (table p hp (box n)) k D
      (fun y => reading hp n (h.projection hK V) y - reading hq n (h'.projection hK Z) y) := by
  simp only [projected_reading h hK,projected_reading h' hK,Tier.average_apply,
    ← mul_sub,← sum_sub_distrib]
  exact average_moment h hp hk
    (F := fun _ y => reading hp n V y - reading hq n Z y) (fun _ => hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
