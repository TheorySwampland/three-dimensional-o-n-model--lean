module

public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Field
public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Pin
public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Length

/-! Insertion of one site far from the window. A strong field first
locks the new spin, which is then replaced by the axis, and the field it
leaves on its neighbours is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

open MeasureTheory
open LayerBridge.Capacity (lock lock_nonneg)
open FixedCenter.Large.Cylinder (lock_le_rate)

variable {N : ℕ+} {β h r c C D : ℝ} {Λ S : Finset Site} {z l : Profile N} {a e : Fin N}
  {p : Site}

theorem pressure_congr {w w' A A' : Profile N} (hw : ∀ x ∈ Λ, w x = w' x)
    (hA : ∀ x ∈ Λ, A x = A' x) : pressure β Λ w A = pressure β Λ w' A' := by
  have h1 : source Λ w A = source Λ w' A' := by
    funext η
    exact Finset.sum_congr rfl fun x _ => by rw [hw x.val x.property, hA x.val x.property]
  unfold pressure
  refine congrArg (fun H => Real.log (LeeYang.partition H)) (funext fun η => ?_)
  rw [action, h1, action]

/-- The strength of the auxiliary field at the inserted site. -/
def peak (p : Site) (M : ℝ) (x : Site) : ℝ := if x = p then M else 0

theorem excess_pin (hβ : 0 ≤ β) (hp : p ∉ Λ) (hS : p ∉ S) (hw : IsWindow a r S z l) (M : ℝ) :
    |excess β e (insert p Λ) ((fun _ => h) + peak p M) z l -
      excess β e Λ ((fun _ => h) + β • count p) z l| ≤
        2 * (6 * β * (Real.exp (12 * β) * lock e (h + M))) := by
  have hq (j : Fin N) : ramp e ((fun _ => h) + peak p M) p j = if j = e then h + M else 0 := by
    simp [ramp, peak]
  have hz := hw.field_support p hS
  have hl := hw.pin_support p hS
  have h1 := pin_bound (Λ := Λ) (e := e) (w := ramp e ((fun _ => h) + peak p M) + z) (A := l) hβ hp
    (M := h + M) (by funext j; rw [Pi.add_apply, hz, add_zero, hq]) hl
  have h2 := pin_bound (Λ := Λ) (e := e) (w := ramp e ((fun _ => h) + peak p M))
    (A := (0 : Profile N)) hβ hp (M := h + M) (funext hq) rfl
  have hr (x) (hx : x ∈ Λ) : ramp e ((fun _ => h) + peak p M) x + ramp e (β • count p) x =
      ramp e ((fun _ => h) + β • count p) x := by
    have hx' : x ≠ p := fun he => hp (he ▸ hx)
    rw [ramp_add e (fun _ => h) (β • count p), ramp_add]
    funext j
    simp [ramp, peak, hx']
  have e1 : pressure β Λ (ramp e ((fun _ => h) + peak p M) + z + ramp e (β • count p)) l =
      pressure β Λ (ramp e ((fun _ => h) + β • count p) + z) l := by
    refine pressure_congr (fun x hx => ?_) fun _ _ => rfl
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, add_right_comm, hr x hx]
  have e2 : pressure β Λ (ramp e ((fun _ => h) + peak p M) + ramp e (β • count p)) 0 =
      pressure β Λ (ramp e ((fun _ => h) + β • count p)) 0 :=
    pressure_congr (fun x hx => hr x hx) fun _ _ => rfl
  rw [e1] at h1
  rw [e2] at h2
  unfold excess
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add h1 h2)) |>.trans_eq
    (two_mul _).symm
  ring

theorem lock_le_exp (e : Fin N) (hh : 0 ≤ h) {t : ℝ} (ht : 0 ≤ t) :
    lock e (h + Real.exp (4 * t)) ≤ Real.sqrt (12 * N) * Real.exp (-t) := by
  have h1 : 1 ≤ h + Real.exp (4 * t) := by
    linarith only [Real.one_le_exp (by positivity : 0 ≤ 4 * t), hh]
  refine (lock_le_rate e h1).trans ?_
  have h2 : Real.exp (2 * t) ≤ Real.sqrt (h + Real.exp (4 * t)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_natCast_mul, show ((2:ℕ):ℝ) * (2 * t) = 4 * t by push_cast; ring]
    linarith only [hh]
  have h3 : 12 * (N:ℝ) / Real.sqrt (h + Real.exp (4 * t)) ≤ 12 * N * (Real.exp (-t))^2 := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : (Real.exp (-t))^2 * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
    calc
      12 * (N:ℝ) = 12 * N * ((Real.exp (-t))^2 * Real.exp (2 * t)) := by rw [h4, mul_one]
      _ ≤ 12 * N * ((Real.exp (-t))^2 * Real.sqrt (h + Real.exp (4 * t))) := by gcongr
      _ = _ := by ring
  refine (Real.sqrt_le_sqrt h3).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]

/-- The constant in the insertion estimate. -/
def insertConstant (N : ℕ+) (β r c C : ℝ) (S : Finset Site) : ℝ :=
  S.card * (N * (2 * r)) * C * (1 + 6 * β * Real.exp c) +
    12 * β * Real.exp (12 * β) * Real.sqrt (12 * N)

theorem insert_bound (hβ : 0 ≤ β) (hh : 0 ≤ h) (hm : MixedBound N β (h/2) c C) (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hae : a ≠ e) (hr : 0 ≤ r) (hrh : 16 * r ≤ h) (hw : IsWindow a r S z l)
    (hp : p ∉ Λ) (hS : p ∉ S) (hD : 0 ≤ D) (hd : ∀ y ∈ S, D ≤ length (p - y)) :
    |gain β e h (insert p Λ) z l - gain β e h Λ z l| ≤
      insertConstant N β r c C S * Real.exp (-(c/8 * D)) := by
  let t := c/8 * D
  have ht : 0 ≤ t := by positivity
  let M := Real.exp (4 * t)
  let B := S.card * (N * (2 * r)) * C
  have hB : 0 ≤ B := by positivity
  let q : Site → ℝ := fun _ => h
  have hpeak (x : Site) : 0 ≤ peak p M x := by
    unfold peak
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hcount (x : Site) : 0 ≤ (β • count p) x := mul_nonneg hβ (count_nonneg p x)
  have h1 : |excess β e (insert p Λ) (q + peak p M) z l - excess β e (insert p Λ) q z l| ≤
      B * Real.exp (-t) := by
    refine (excess_change (D := D) hm hC hc hae hr hrh hw (fun _ => le_rfl) hpeak
      fun x _ hx y hy => ?_).trans ?_
    · have hx' : x = p := by
        by_contra hn
        exact hx (ite_eq_right hn)
      exact hx' ▸ hd y hy
    · have hs : ∑ x : ↥(insert p Λ), peak p M x.val = M := by
        rw [Finset.sum_coe_sort (insert p Λ) (peak p M)]
        simp [peak]
      have he : M * Real.exp (-(c * D)) ≤ Real.exp (-t) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        unfold t
        nlinarith only [mul_nonneg hc hD]
      rw [hs]
      calc
        _ = B * (M * Real.exp (-(c * D))) := by unfold B; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he hB
  have h2 := (excess_pin (e := e) (h := h) hβ hp hS hw M).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lock_le_exp e hh ht)
      (Real.exp_pos (12 * β)).le) (by positivity : 0 ≤ 6 * β)) (zero_le_two))
  have h3 : |excess β e Λ (q + β • count p) z l - excess β e Λ q z l| ≤
      6 * β * B * Real.exp c * Real.exp (-t) := by
    refine (excess_change (D := D - 1) hm hC hc hae hr hrh hw (fun _ => le_rfl) hcount
      fun x _ hx y hy => ?_).trans ?_
    · have hx' : count p x ≠ 0 := fun h0 => hx (by simp [h0])
      exact (sub_le_sub_right (hd y hy) 1).trans (length_of_count hx' y)
    · have hs : ∑ x : ↥Λ, (β • count p) x.val ≤ 6 * β := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (sum_count_le p Λ) hβ
      have he : Real.exp (-(c * (D - 1))) ≤ Real.exp c * Real.exp (-t) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        unfold t
        nlinarith only [mul_nonneg hc hD]
      calc
        _ ≤ 6 * β * (S.card * (N * (2 * r)) * (C * (Real.exp c * Real.exp (-t)))) := by
          gcongr
        _ = _ := by unfold B; ring
  rw [gain_eq, gain_eq]
  have h4 : excess β e (insert p Λ) q z l - excess β e Λ q z l =
      -(excess β e (insert p Λ) (q + peak p M) z l - excess β e (insert p Λ) q z l) +
      (excess β e (insert p Λ) (q + peak p M) z l - excess β e Λ (q + β • count p) z l) +
      (excess β e Λ (q + β • count p) z l - excess β e Λ q z l) := by ring
  rw [h4]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  unfold insertConstant B
  ring

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
