module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Scale
public import UniqueCFT.Entropy.Strip.Upper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The upper comparison with tilted rectangles allows a factor
1+λ and a fixed end cost. The end cost may depend on the physical
gap, the outer margin and λ, but is fixed before the rectangle grows.
A single small parameter suffices for all three perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Filter Set
open scoped Topology

/-- Only rectangles whose length dominates the depth are needed. -/
def Upper (S : Finset Site → ℝ) (Z : ℝ → ℝ) (N : ℕ → ℝ) : Prop :=
  ∀ w δ r : ℝ, 0 < δ → 2 * δ < w → 0 < r → ∃ A : ℝ,
    ∀ D W : ℝ, 0 < D → D ≤ W → ∀ y : ℝ,
      (1 + r) * (W + 2 * δ) * Z (w - 2 * δ) + A < y →
      ∀ᶠ n in atTop, stripMI S (D * N n) (W * N n) (w * N n) < y

variable {S : Finset Site → ℝ} {Z : ℝ → ℝ} {N : ℕ → ℝ} {b C d θ m x y : ℝ}

private theorem margin (hz : ContinuousAt Z 2) (hy : Z 2 < y) :
    ∃ θ : ℝ, 0 < θ ∧ 8 * θ ≤ 1 ∧ (1 + θ) * Z (2 - 6 * θ) < y := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hw := (ht.const_mul 6).const_sub 2
  rw [mul_zero, sub_zero] at hw
  have hu := (ht.const_add 1).mul (hz.tendsto.comp hw)
  rw [add_zero, one_mul] at hu
  have hs : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioc 0 (1 / 8) := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨θ, hθ, he⟩ := (hs.and (hu.eventually_lt_const hy)).exists
  exact ⟨θ, hθ.1, by linarith only [hθ.2], he⟩

private def price (θ z A m : ℝ) :=
  (1 + θ) * ((m ^ 2 + m + 2 * θ) * 2 + 2 * θ) * z + A + 1

private theorem diagonal (hθ : 0 < θ) (z A C : ℝ) :
    Tendsto (fun m : ℝ => price θ z A m / (m ^ 2 * 2) + 50 * C / (m * θ * 2))
      atTop (𝓝 ((1 + θ) * z)) := by
  let a := (1 + θ) * z
  have ha : Tendsto (fun m : ℝ => a / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hb : Tendsto (fun m : ℝ => (3 * a * θ + (A + 1) / 2) / m ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hc : Tendsto (fun m : ℝ => 50 * C / (m * θ * 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_id : Tendsto (fun m : ℝ => m) atTop atTop).atTop_mul_const hθ).atTop_mul_const
        two_pos)
  have he := ((ha.const_add a).add hb).add hc
  rw [add_zero, add_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  unfold a price
  field_simp
  ring

private theorem scaled (hs : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hc : StripPartition S C d) (hC : 0 ≤ C)
    (hx : 0 < x) (hm : 8 ≤ m) (hθ : 0 < θ) (hθ' : 8 * θ ≤ 1)
    (hd : d ≤ θ * (2 * x)) :
    x * stripGap S (2 * x) ≤
      stripMI S ((m + 2 * θ) * 2 * x) ((m ^ 2 + m + 2 * θ) * 2 * x)
        ((1 - 2 * θ) * 2 * x) / (m ^ 2 * 2) + 50 * C / (m * θ * 2) := by
  have hm' : 0 < m := by linarith only [hm]
  refine (mul_le_mul_of_nonneg_left (hs.gap_upper he hp hc hC
    (mul_pos two_pos hx) hm hθ hθ' hd) hx.le).trans_eq ?_
  rw [mul_assoc (m + _), mul_assoc (m ^ 2 + _ + _), mul_assoc (1 - _)]
  field_simp

theorem Upper.eventually (hu : Upper S Z N) (hs : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d)
    (hc : StripPartition S C d) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop)
    (hz : ContinuousAt Z 2) (hy : Z 2 < y) :
    ∀ᶠ n in atTop, N n * stripGap S (2 * N n) < y := by
  obtain ⟨θ, hθ, hθ', ht⟩ := margin hz hy
  obtain ⟨A, ha⟩ := hu ((1 - 2 * θ) * 2) θ θ hθ (by linarith only [hθ']) hθ
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop 8).and
    ((diagonal hθ (Z (2 - 6 * θ)) A C).eventually_lt_const ht)).exists
  have hm₀ : 0 < m := by linarith only [hm]
  have hj := ha ((m + 2 * θ) * 2) ((m ^ 2 + m + 2 * θ) * 2) (by positivity)
    (by linarith only [sq_nonneg m]) (price θ (Z (2 - 6 * θ)) A m)
    (by rw [show (1 - 2 * θ) * 2 - 2 * θ = 2 - 6 * θ by ring]; exact lt_add_one _)
  filter_upwards [hj, hN.eventually_gt_atTop 0,
    ((hN.const_mul_atTop two_pos).const_mul_atTop hθ).eventually_ge_atTop d] with n hn hn₀ hd
  exact (scaled hs he hp hc hC hn₀ hm hθ hθ' hd).trans_lt
    ((add_le_add (div_le_div_of_nonneg_right hn.le (by positivity)) le_rfl).trans_lt hm')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube
end
