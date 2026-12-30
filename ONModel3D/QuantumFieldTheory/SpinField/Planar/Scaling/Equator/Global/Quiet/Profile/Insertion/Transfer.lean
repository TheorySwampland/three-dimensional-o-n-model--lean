module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Path
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a signed local reading across the full source interval.
Any growth power strictly below nine quarters gives a summable
loss. Both estimates retain the price at the last wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open QFTInfra.Foundation (Point)

def transferCost (A C p : ℝ) := A*C*8^(9/4:ℝ)*2^p*dyadicCost (9/4-p)

variable {F : Frame} {N : ℕ} {r d u v B A M C p Q : ℝ} {z : Site} {X H : Observable}
    {f : Point 2 → ℝ}

theorem transferCost_pos (ha : 0 < A) (hc : 0 < C) (hp : p < 9/4) :
    0 < transferCost A C p := by
  have h := zero_lt_one.trans_le (dyadicCost_ge (sub_pos.mpr hp))
  unfold transferCost
  positivity

private theorem term_le (hp : 0 ≤ p) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (hh : v ≤ 2*u) :
    (d/u)^p * expense (8*v) ≤ 8^(9/4:ℝ)*2^p*d^p * v^(9/4-p) := by
  have h₀ : d/u ≤ 2*d/v := by
    rw [div_le_div_iff₀ hu hv]
    linarith only [mul_le_mul_of_nonneg_right hh hd.le]
  refine (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) h₀ hp)
    (show 0 ≤ expense (8*v) by unfold expense; positivity)).trans_eq ?_
  rw [expense,div_rpow (by positivity) hv.le,mul_rpow zero_le_two hd.le,
    mul_rpow (by norm_num) hv.le,rpow_sub hv]
  ring

theorem Corridor.change (h : F.Corridor r d N) (hν : IsFreeBoundaryState betaChi F.ν)
    (hc : LocalCost F.ν B C N) (ha : Price.Rate A) (hf : PositiveSource f B)
    (hx : IsBoundedObservable X) (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site))
    (ho : F.Clear d z H M) (hp : p ∈ Ico (0:ℝ) (9/4)) (hq : 0 ≤ Q)
    (hP : ∀ u ∈ Icc r d, prediction X (Count.inner (exp F.t) u) ≤ Q * (d/u)^p) :
    |F.through z f X H r - F.through z f X H d| ≤ transferCost A C p * Q * M * expense d := by
  have hd := h.start.trans_le h.order
  have hA := ha.pos
  have hC := hc.positive
  have hM := ho.nonneg
  let K := A*C*8^(9/4:ℝ)*2^p*Q*M*d^p
  have he : 0 ≤ K := by unfold K; positivity
  refine (dyadic h.start h.order (sub_pos.mpr hp.2) he (F.through z f X H) ?_).trans_eq ?_
  · intro u v hu huv hv hh
    have hu' := h.start.trans_le hu
    have hv' := hu'.trans_le huv
    have ht := term_le hp.1 hd hu' hv' hh
    refine (h.step hν hc ha hf hx hs ho hu huv hv).trans ?_
    calc
      _ ≤ A * (Q * (d/u)^p) * (M * (expense (8*v) * C)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP _ ⟨hu,huv.trans hv⟩)
          hA.le) (by unfold expense; positivity)
      _ = (A*Q*M*C) * ((d/u)^p * expense (8*v)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A*Q*M*C)).trans_eq
        (by unfold K; ring)
  have hv : d^p * d^(9/4-p) = expense d := by
    rw [← rpow_add hd,expense,show p + (9/4-p) = 9/4 by ring]
  rw [← hv]
  unfold K transferCost
  ring

theorem Corridor.transfer (h : F.Corridor r d N) (hν : IsFreeBoundaryState betaChi F.ν)
    (hc : LocalCost F.ν B C N) (ha : Price.Rate A) (hf : PositiveSource f B)
    (hx : IsBoundedObservable X) (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site))
    (ho : F.Clear d z H M) (hp : p ∈ Ico (0:ℝ) (9/4)) (hq : 0 ≤ Q)
    (hP : ∀ u ∈ Icc r d, prediction X (Count.inner (exp F.t) u) ≤ Q * (d/u)^p) :
    |F.through z f X H r| ≤ (A + transferCost A C p) * Q * M := by
  have hd := h.start.trans_le h.order
  have hm := (expense_mem (v := d) ⟨hd,by linarith only [h.stop,hd]⟩).2
  have ht := transferCost_pos ha.pos hc.positive hp.2
  have he := hP d ⟨h.order,le_rfl⟩
  rw [div_self hd.ne',one_rpow,mul_one] at he
  have h₀ := (h.terminal hν ha hf hx hs ho).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he ha.pos.le) ho.nonneg)
  have h₁ := (h.change hν hc ha hf hx hs ho hp hq hP).trans
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg ht.le hq) ho.nonneg) hm)
  have h₂ := abs_sub_le (F.through z f X H r) (F.through z f X H d) 0
  rw [sub_zero,sub_zero] at h₂
  linarith only [h₀,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
