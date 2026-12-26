module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Regular
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! A same-sign insertion costs at most the one-point mean, including when
some of the unregularized charge moments vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open Filter LeeYang
open scoped Topology
open LayerBridge.Capacity (mean_const mean_sub)
open ExternalField.Decay (continuous_coord)

variable {N : ℕ+} {V : Type} [Fintype V] [DecidableEq V] {i j : Fin N} {H : (V → Spin N) → ℝ}

omit [DecidableEq V] in
theorem charge_nil (i j : Fin N) (hc : Continuous H) : mean H (charge i j []) = 1 := by
  rw [show charge i j ([] : List V) = fun _ => 1 from by funext σ; simp [charge], mean_const hc]

theorem regular_le (hij : i ≠ j) (h : Admits j H)
    (hp : ∀ l, 0 ≤ mean H (charge i j l)) {r : ℝ} (hr : 0 < r) (x : V) (l : List V) :
    regular H i j r l [x] ≤ mean H (fun σ => (σ x).val i) * regular H i j r l [] := by
  induction l with
  | nil => simp only [regular, charge_single, charge_nil _ _ h.1, mul_one, le_refl]
  | cons y l ih =>
    have hh := regular_rayleigh hij h hr x y l
    refine le_of_mul_le_mul_right ?_ (regular_pos h.1 hp hr l)
    calc
      _ ≤ regular H i j r l [x] * regular H i j r (y :: l) [] := by
        simp only [regular]
        linarith only [hh]
      _ ≤ _ := (mul_le_mul_of_nonneg_right ih (regular_pos h.1 hp hr (y :: l)).le).trans_eq
        (by ring)

theorem charge_le (hij : i ≠ j) (h : Admits j H)
    (hp : ∀ l, 0 ≤ mean H (charge i j l)) (x : V) (l : List V) :
    mean H (charge i j (x :: l)) ≤
      mean H (fun σ => (σ x).val i) * mean H (charge i j l) := by
  have hl (k : List V) := ((regular_continuous H i j l.reverse k).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 := le_of_tendsto_of_tendsto (hl [x]) ((hl []).const_mul (mean H (fun σ => (σ x).val i)))
    (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact regular_le hij h hp hr x l.reverse)
  rw [regular_zero, regular_zero, List.reverse_reverse, List.append_nil,
    charge_perm i j (List.perm_append_singleton x l)] at h0
  exact h0

theorem charge_pow_le (hij : i ≠ j) (h : Admits j H)
    (hp : ∀ l, 0 ≤ mean H (charge i j l)) (x : V) (k : ℕ) :
    mean H (fun σ => ((((σ x).val i : ℂ) + Complex.I * (σ x).val j)^k).re) ≤
      (mean H (fun σ => (σ x).val i))^k := by
  have he : (fun σ : V → Spin N => ((((σ x).val i : ℂ) + Complex.I * (σ x).val j)^k).re) =
      charge i j (List.replicate k x) := by
    funext σ
    simp [charge]
  rw [he]
  have hm := hp [x]
  rw [charge_single] at hm
  clear he
  induction k with
  | zero => rw [List.replicate_zero, charge_nil i j h.1, pow_zero]
  | succ k ih =>
    rw [List.replicate_succ, pow_succ']
    exact (charge_le hij h hp x _).trans (mul_le_mul_of_nonneg_left ih hm)

variable {E : Type} [Fintype E] {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem charge_pair_mean (f : V → ℝ) (x y : V) :
    mean (A.action f) (charge A.i A.j [x,y]) = A.m f x * A.m f y - A.defect f x y := by
  rw [charge_pair, mean_sub _ (F := fun σ => (σ x).val A.i * (σ y).val A.i)
    (G := fun σ => (σ x).val A.j * (σ y).val A.j) ((continuous_coord x A.i).mul (continuous_coord y A.i))
    ((continuous_coord x A.j).mul (continuous_coord y A.j)) (continuous_action A f)]
  unfold Frame.defect Frame.T
  ring

theorem defect_le (hp : ∀ l, 0 ≤ mean (A.action f) (charge A.i A.j l)) (x y : V) :
    A.defect f x y ≤ A.m f x * A.m f y :=
  sub_nonneg.mp ((hp [x,y]).trans_eq (charge_pair_mean A f x y))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
