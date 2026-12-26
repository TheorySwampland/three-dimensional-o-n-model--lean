module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! For every pair of dual potentials the lower and upper barriers are ordered,
and along a transport ray in the contact set they coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Transport Set MeasureTheory

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)
variable {K : Set (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
  {φ ψ : (ι → ℝ) → ℝ} {c : ℝ → ℝ} {H s : ℝ}
  {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)}

/-- The lower barrier from the starting point `x`. -/
def lower (c : ℝ → ℝ) (φ : E → ℝ) (s : ℝ) (x w : E) : ℝ := φ x - action c s (x - w)

/-- The upper barrier from the endpoint `y`. -/
def upper (c : ℝ → ℝ) (ψ : E → ℝ) (s : ℝ) (y w : E) : ℝ := action c (1 - s) (w - y) - ψ y

theorem lower_le_upper (hc : Smooth c) (hs : s ∈ Ioo 0 1) (hd : Dual K (cost c) π φ ψ)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (w : E) : lower c φ s x w ≤ upper c ψ s y w := by
  unfold lower upper
  linarith only [hd.le x hx y hy, action_split hc hs x y w]

/-- Every supporting paraboloid of a lower barrier is an admissible candidate. -/
theorem lower_minorant (hc : Smooth c) (hb : ∀ x, deriv (deriv c) x ≤ 1) (hs : s ∈ Ioo 0 1)
    (hd : Dual K (cost c) π φ ψ) {x : E} (hx : x ∈ K) (w : E) :
    Minorant K (upper c ψ s) s⁻¹ w (lower c φ s x w, velocity c s (x - w)) := by
  intro y hy v
  refine le_trans ?_ (lower_le_upper hc hs hd hx hy (w + v))
  have h := action_tangent hc hb hs.1 (x - w) (-v)
  rw [show x - w + -v = x - (w + v) by abel, dotProduct_neg, neg_dotProduct_neg] at h
  dsimp only [lower]
  linarith only [h]

theorem upper_tangent (hc : Smooth c) (hb : ∀ x, deriv (deriv c) x ≤ 1) (hs : s ∈ Ioo 0 1)
    (ψ : E → ℝ) (y w v : E) : upper c ψ s y (w + v) ≤ upper c ψ s y w +
      dotProduct (velocity c (1 - s) (w - y)) v + (1 - s)⁻¹ / 2 * dotProduct v v := by
  unfold upper
  rw [show w + v - y = w - y + v by abel]
  linarith only [action_tangent hc hb (sub_pos.mpr hs.2) (w - y) v]

theorem upper_second (hc : Smooth c) (hb : ∀ x, deriv (deriv c) x ≤ 1) (hs : s ∈ Ioo 0 1)
    (ψ : E → ℝ) (y w v : E) : upper c ψ s y (w + v) + upper c ψ s y (w - v) ≤
      2 * upper c ψ s y w + (1 - s)⁻¹ * dotProduct v v := by
  have h := upper_tangent hc hb hs ψ y w (-v)
  rw [← sub_eq_add_neg w v, dotProduct_neg, neg_dotProduct_neg] at h
  linarith only [h, upper_tangent hc hb hs ψ y w v]

theorem upper_increment (hc : Smooth c) (hp : ∀ x, |deriv c x| ≤ H) (hs : s ∈ Ioo 0 1)
    (ψ : E → ℝ) (y w v : E) :
    upper c ψ s y (w + v) ≤ upper c ψ s y w + H * ∑ i, |v i| := by
  unfold upper
  rw [show w + v - y = w - y + v by abel]
  linarith only [action_increment hc hp (sub_pos.mpr hs.2) (w - y) v]

omit [Fintype ι] in
theorem fst_sub_point (s : ℝ) (x y : E) : x - point s (x, y) = s • (x - y) := by
  ext i
  simp only [point, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
theorem point_sub_snd (s : ℝ) (x y : E) : point s (x, y) - y = (1 - s) • (x - y) := by
  ext i
  simp only [point, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem action_displacement (c : ℝ → ℝ) (hs : 0 < s) (x y : E) :
    action c s (s • (x - y)) = s * cost c (x, y) := by
  simp only [action, cost, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hs.ne', Pi.sub_apply]

omit [Fintype ι] in
theorem velocity_displacement (c : ℝ → ℝ) (hs : 0 < s) (x y : E) :
    velocity c s (s • (x - y)) = speed c (x, y) := by
  ext i
  simp only [velocity, speed, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hs.ne', Pi.sub_apply]

theorem envelope_contact (hc : Smooth c) (hb : ∀ x, deriv (deriv c) x ≤ 1) (hs : s ∈ Ioo 0 1)
    (hd : Dual K (cost c) π φ ψ) (he : Envelope K (upper c ψ s) s⁻¹ f g)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (heq : φ x + ψ y = cost c (x, y)) :
    lower c φ s x (point s (x, y)) = f (point s (x, y)) ∧
    f (point s (x, y)) = upper c ψ s y (point s (x, y)) ∧
    g (point s (x, y)) = speed c (x, y) := by
  let w := point s (x, y)
  have h1 : lower c φ s x w ≤ f w := he.maximal _ _ (lower_minorant hc hb hs hd hx w)
  have h2 := he.le w hy
  have h3 : lower c φ s x w = upper c ψ s y w := by
    rw [lower, upper, fst_sub_point, point_sub_snd, action_displacement c hs.1,
      action_displacement c (sub_pos.mpr hs.2)]
    linarith only [heq]
  have h4 := h2.antisymm (h3.symm.trans_le h1)
  refine ⟨h3.trans h4.symm, h4, ?_⟩
  have h5 := he.contact hy h4 (upper_tangent hc hb hs ψ y w)
  rw [point_sub_snd, velocity_displacement c (sub_pos.mpr hs.2)] at h5
  exact h5

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
