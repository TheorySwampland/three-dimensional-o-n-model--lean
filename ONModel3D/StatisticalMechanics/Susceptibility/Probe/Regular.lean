module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Leg

/-! Insertions of like charges, regularized by a positive constant at each leg.
The real Rayleigh inequality applies to every regularization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang
open LayerBridge.Capacity (mean_const)
open PhaseDiagram.Decay.Product

variable {N : ℕ+} {V : Type} [Fintype V] {i j : Fin N} {H : (V → Spin N) → ℝ}

/-- `l` is the list of regularized factors and `k` the list of exact factors. -/
def regular (H : (V → Spin N) → ℝ) (i j : Fin N) (r : ℝ) : List V → List V → ℝ
  | [], k => mean H (charge i j k)
  | y :: l, k => r * regular H i j r l k + regular H i j r l (y :: k)

theorem regular_nonneg (hp : ∀ l, 0 ≤ mean H (charge i j l)) {r : ℝ} (hr : 0 ≤ r)
    (l k : List V) : 0 ≤ regular H i j r l k := by
  induction l generalizing k with
  | nil => exact hp k
  | cons y l ih => exact add_nonneg (mul_nonneg hr (ih k)) (ih (y :: k))

theorem regular_pos (hc : Continuous H) (hp : ∀ l, 0 ≤ mean H (charge i j l))
    {r : ℝ} (hr : 0 < r) (l : List V) : 0 < regular H i j r l [] := by
  induction l with
  | nil => rw [regular, show charge i j ([] : List V) = fun _ => 1 from by funext σ; simp [charge], mean_const hc]; exact one_pos
  | cons y l ih =>
    exact add_pos_of_pos_of_nonneg (mul_pos hr ih) (regular_nonneg hp hr.le _ _)

theorem regular_continuous (H : (V → Spin N) → ℝ) (i j : Fin N) (l k : List V) :
    Continuous (fun r => regular H i j r l k) := by
  induction l generalizing k with
  | nil => exact continuous_const
  | cons y l ih => exact (continuous_id.mul (ih k)).add (ih (y :: k))

theorem regular_zero (H : (V → Spin N) → ℝ) (i j : Fin N) (l k : List V) :
    regular H i j 0 l k = mean H (charge i j (l.reverse ++ k)) := by
  induction l generalizing k with
  | nil => simp [regular]
  | cons y l ih => simp [regular, ih]

omit [Fintype V] in
theorem charge_perm {l k : List V} (i j : Fin N) (h : l.Perm k) :
    charge i j l = charge i j k := by
  funext σ
  unfold charge
  exact congrArg Complex.re (h.map _).prod_eq

omit [Fintype V] in
theorem charge_single (i j : Fin N) (x : V) : charge i j [x] = fun σ => (σ x).val i := by
  funext σ
  simp [charge]

omit [Fintype V] in
theorem charge_pair (i j : Fin N) (x y : V) :
    charge i j [x,y] = fun σ => (σ x).val i * (σ y).val i - (σ x).val j * (σ y).val j := by
  funext σ
  simp [charge, Complex.mul_re]

variable [DecidableEq V]

theorem regular_shear (hij : i ≠ j) (hc : Continuous H) {r : ℝ} (hr : 0 < r)
    (l k : List V) :
    r^l.length * sheared H j (l.map fun y => (-r⁻¹, leg i j y)) (k.map (leg i j)) =
      (-1 : ℝ)^k.length * regular H i j r l k := by
  induction l generalizing k with
  | nil => simp [sheared_nil, moment_leg hij, regular]
  | cons y l ih =>
    rw [List.map_cons, sheared_cons hc, List.length_cons, pow_succ, regular]
    have h := ih (y :: k)
    rw [List.map_cons, List.length_cons, pow_succ] at h
    rw [mul_assoc (r ^ l.length), mul_add, ← mul_assoc r (-r⁻¹), mul_neg, mul_inv_cancel₀ hr.ne']
    linear_combination r * (ih k) - h

theorem regular_rayleigh (hij : i ≠ j) (h : Admits j H) {r : ℝ} (hr : 0 < r)
    (x y : V) (l : List V) :
    regular H i j r l [y,x] * regular H i j r l [] ≤
      regular H i j r l [x] * regular H i j r l [y] := by
  have : Nonempty V := ⟨x⟩
  let L := l.map fun z => (-r⁻¹, leg i j z)
  have hl : ∀ p ∈ L, p.2 ∈ causal V j := by
    intro p hp
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hp
    exact leg_causal hij z
  have hs := sheared_causal h (leg_causal hij y) (leg_causal hij x) hl
    (k := []) (by simp)
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg (r^l.length))
  rw [sq, mul_mul_mul_comm, mul_mul_mul_comm (r^l.length) (r^l.length)] at hm
  have e (k : List V) := regular_shear hij h.1 hr l k
  have e0 := e []
  have ex := e [x]
  have ey := e [y]
  have eyx := e [y,x]
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, pow_zero,
    one_mul] at e0 ex ey eyx
  simpa [L, e0, ex, ey, eyx] using hm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
