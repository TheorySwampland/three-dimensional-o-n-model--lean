module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Transfer.Scale

/-! A measured displacement cost can have a higher-order time allowance
without assuming that the displacement is bounded by the time scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap

open Asymptotics Filter Radial
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] {l : Filter ℕ}
    {w : ℕ → ℝ} {d : ℕ → X} {k : ℕ}

private theorem small (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) : Meet.Small l d w :=
  ⟨hd, ht, Eventually.of_forall fun n => (hw n).le⟩

theorem positiveScale (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) (hk : 0 < k) :
    Meet.PositiveScale l (Measured.cost d w k) :=
  (small hw ht hd).positive (Eventually.of_forall hw) hk

theorem price (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) (hk : 0 < k) :
    Measured.cost d w k =O[l] Measured.cost d w 1 ∧
      (fun n => Measured.cost d w 1 n ^ k) =O[l] Measured.cost d w k := by
  have ha := Measured.positive hw d 1
  have hρ := Measured.positive hw d k
  constructor
  · apply IsBigO.of_norm_eventuallyLE
    filter_upwards [ht.eventually_le_const zero_lt_one] with n hn
    rw [Real.norm_of_nonneg (hρ n).le]
    change ‖d n‖ + w n ^ k ≤ ‖d n‖ + w n ^ 1
    exact add_le_add le_rfl (pow_le_pow_of_le_one (hw n).le hn hk)
  · apply IsBigO.of_bound (2 ^ (k - 1))
    filter_upwards [(small hw ht hd).unit] with n hn
    rw [Real.norm_of_nonneg (pow_nonneg (ha n).le k),
      Real.norm_of_nonneg (hρ n).le]
    change (‖d n‖ + w n ^ 1) ^ k ≤ 2 ^ (k - 1) * (‖d n‖ + w n ^ k)
    rw [pow_one]
    refine (add_pow_le (norm_nonneg _) (hw n).le k).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (pow_nonneg zero_le_two _)
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg (d n)) hn hk

theorem window (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) (hk : 0 < k) :
    Meet.window (Measured.cost d w k) =O[l] Meet.window w :=
  Meet.Weight.window_le (small hw ht hd) (Eventually.of_forall hw) hk

variable [NormedSpace ℝ X]

theorem next (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) (hk : 0 < k) (hnext : (fun n => w (n + 1)) =O[l] w)
    (hp : ∃ p : Path.Series.Family ℕ X X, Meet.BoundedCoeff l p ∧
      (∀ n, Path.origin (p n) = d n) ∧ Path.Move.Adjacent l (Measured.cost d w 1) d p) :
    (fun n => Measured.cost d w k (n + 1)) =O[l] Measured.cost d w k := by
  obtain ⟨p, hp, ho, ha⟩ := hp
  have hscale := positiveScale hw ht hd (k := 1) Nat.one_pos
  have hjump : (fun n => d (n + 1) - d n) =O[l] Measured.cost d (Measured.cost d w 1) k := by
    simpa only [ho] using Measured.origin_jump (Measured.positive hw d 1) hscale.zero
      (Measured.displacement hw d 1) hp ha k
  have hdisp : d =O[l] Measured.cost d w k := Measured.displacement hw d k
  have hprice : Measured.cost d (Measured.cost d w 1) k =O[l] Measured.cost d w k :=
    hdisp.norm_left.add (price hw ht hd hk).2
  have hdis : (fun n => d (n + 1)) =O[l] Measured.cost d w k :=
    ((hjump.trans hprice).add hdisp).congr_left fun n => sub_add_cancel _ _
  exact hdis.norm_left.add ((hnext.pow k).trans (Transfer.allowance hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap
end
