module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.AngleLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadratic

/-! The same-temperature version of the double-angle polynomial. A
common additive centering of the heat mark cancels. Both coefficients
use the same real perturbation in the two angular systems. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle

open Filter StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge readCharge_one readCharge_inv)
open scoped Topology

variable {I : Type} (w : Charge I → ℝ) (p r : Charge I) (b : ℝ)

/-- Covariance with the outer magnetic word, divided by its expectation. -/
def response (x : Charge I) : ℝ := pair w p x / w p - w x

/-- Local product with the heat insertion centered by `b`. -/
def thermal (x : Charge I) : ℝ := pair w x r - b * w x

/-- Normalized response of the joint heat and magnetic insertion. -/
def joint (x : Charge I) : ℝ :=
  triple w p r x / w p - pair w x r - b * response w p x

/-- The difference of the two placements of the heat mark. -/
def placement (x y : Charge I) : ℝ :=
  w x * joint w p r b y - thermal w r b x * response w p y

theorem diagonal (x : Charge I) : placement w p r b x x = mixed w p r x x / w p := by
  unfold placement joint thermal response mixed
  simp only [div_eq_mul_inv]
  ring

theorem off_diagonal (x y : Charge I) :
    placement w p r b (x/y) (x*y) + placement w p r b (x*y) (x/y) =
      merged w p r x y / w p := by
  unfold placement joint thermal response merged mixed
  simp only [div_eq_mul_inv]
  ring

variable {J : Type} [Fintype J]

/-- Signed integral of the linear density on a finite lattice. -/
def linear (s : J → Charge I) (c : J → ℝ) : ℝ :=
  ∑ i, c i * placement w p r b (s i) (s i)

/-- Both combined words use the very same pair of magnetic configurations. -/
def square (s : J → Charge I) (c : J → ℝ) : ℝ :=
  ∑ i, c i * ∑ j, c j * (placement w p r b (s i / s j) (s i * s j) +
    placement w p r b (s i * s j) (s i / s j))

variable {w p r}

/-- The common positive factor can include any chosen heat unit.
The magnetic test weights may include independent leg factors. -/
theorem Positive.centered (h : Positive w p r) (h₁ : w 1 = 1)
    (hi : ∀ x, w x⁻¹ = w x) (hp : 0 ≤ w p) (s : J → Charge I) (c : J → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) :
    0 ≤ 2 * (τ * (mark w p r / w p)) + 4*u * (τ * linear w p r b s c) +
      u^2 * (τ * square w p r b s c) := by
  have hq := mul_nonneg hτ (div_nonneg (h.cosine h₁ hi s c u) hp)
  simp only [linear, square, diagonal, off_diagonal, ← mul_div_assoc, ← Finset.sum_div]
  exact hq.trans_eq (by ring)

theorem free_centered {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (p r : Charge Site) (s : J → Charge Site) (c : J → ℝ) (u : ℝ) :
    let v := readCharge (freeState β)
    0 ≤ 2 * (τ * (mark v p r / v p)) + 4*u * (τ * linear v p r b s c) +
      u^2 * (τ * square v p r b s c) :=
  Positive.centered (p := p) (r := r) (w := readCharge (freeState β)) b
    (free hβ p r) (readCharge_one _) (readCharge_inv _)
    ((NonGaussian.Dipole.local_charge p).nonneg hβ) s c hτ u

/-- Pass the lattice inequalities to their three limits. Both the
finite set of tested configurations and its weights may vary with the
mesh. The only quantitative input here is the cost of the quadratic term. -/
theorem limit {J : ℕ → Type} [∀ n, Fintype (J n)]
    {β τ b : ℕ → ℝ} {p r : ℕ → Charge Site}
    {s : ∀ n, J n → Charge Site} {c : ∀ n, J n → ℝ}
    {y w L Q D E : ℝ}
    (hβ : ∀ᶠ n in atTop, 0 ≤ β n) (hτ : ∀ᶠ n in atTop, 0 ≤ τ n)
    (hy : Tendsto (fun n => let v := readCharge (freeState (β n))
      τ n * (mark v (p n) (r n) / v (p n))) atTop (𝓝 y))
    (hl : Tendsto (fun n => τ n * linear (readCharge (freeState (β n)))
      (p n) (r n) (b n) (s n) (c n)) atTop (𝓝 L))
    (hq : Tendsto (fun n => τ n * square (readCharge (freeState (β n)))
      (p n) (r n) (b n) (s n) (c n)) atTop (𝓝 Q))
    (hcost : Q ≤ D * (|w| + E)) : Quadratic y w L Q D E := by
  refine ⟨fun u => ge_of_tendsto (((hy.const_mul 2).add
    (hl.const_mul (4*u))).add (hq.const_mul (u^2))) ?_, hcost⟩
  filter_upwards [hβ, hτ] with n hn ht using
    free_centered (b n) hn ht (p n) (r n) (s n) (c n) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Angle
