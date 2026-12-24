module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Matrix
import Mathlib.Tactic

/-! The exponential moment of separate windows as an input, center/smooth.md
and enlarge.md, lines 26–46, and the proof that the cube readings only depend
on the projections to the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory Filter PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {m : ℕ}

/-- A function of the projections of the spins to the plane. -/
def PlaneReading (i j : Fin N) {Q A : Type*} (F : (Q → Spin N) → A) : Prop :=
  ∀ ω ω' : Q → Spin N, (∀ y, planar i j (ω y).val = planar i j (ω' y).val) → F ω = F ω'

/-- The error per site for windows of `m^3` sites and functions bounded by `A`,
with noise `ς` and an auxiliary field `κ`. -/
def windowError (m : ℕ) (A s ς κ : ℝ) : ℝ :=
  s * A * ς^2 / Real.sqrt ((m:ℝ)^3) + s^2 * A^2 / (m:ℝ)^3 + κ ^ (126/125 : ℝ) +
    s * A * κ ^ (1/250 : ℝ) / (ς * Real.sqrt ((m:ℝ)^3)) + s^2 * A^2 / ((m:ℝ)^3 * κ * ς^2)

/-- The exponential moment bound for separate windows with finitely many types. -/
def WindowBound (N : ℕ+) (β : ℝ) (i j : Fin N) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (c : Covering) (m : ℕ) (Θ : Type) [Finite Θ]
    (Y : Θ → (↥(cube m) → Spin N) → ℝ) (A s ς κ : ℝ), 0 < m → 0 < A → 0 < s → 0 < ς → ς ≤ 1 →
      0 < κ → κ ≤ 1 → C * s * A ≤ ς^2 * κ → (∀ θ, Continuous (Y θ)) →
      (∀ θ, PlaneReading i j (Y θ)) → (∀ θ ω, |Y θ ω| ≤ A) → ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ (P : Finset (c.Cell n)) (τ : c.Cell n → Θ),
          (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ u v, chart (c.map n) m x u ≠ chart (c.map n) m y v) →
          Real.log (mean (action (N := N) β (c.map n)) fun σ =>
            Real.exp (s * ∑ x ∈ P, Y (τ x) (σ ∘ chart (c.map n) m x))) ≤
          s * (∑ x ∈ P, mean (action (N := N) β (c.map n)) fun σ =>
            Y (τ x) (σ ∘ chart (c.map n) m x)) +
            Fintype.card (c.Cell n) * (C * windowError m A s ς κ + ε)

section Weight

variable (h : i ≠ j) {I L : Type} [Fintype L] (ι : L → I)

/-- An invariant part of the energy cancels in the conditional average. -/
theorem cond_congr_steady {H H' K F : (I → Spin N) → ℝ} (hK : Steady h ι K)
    (he : ∀ σ, H σ = K σ + H' σ) (σ : I → Spin N) : cond h ι H F σ = cond h ι H' F σ := by
  have h0 : Real.exp (K σ) ≠ 0 := (Real.exp_pos _).ne'
  simp only [cond, average, mass, he, hK _ σ, Real.exp_add, smul_eq_mul, mul_assoc,
    integral_const_mul]
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ h0, one_mul]

omit [Fintype L] in
theorem planar_move (y : L → Circle) (σ : I → Spin N) (x : I) :
    planar i j (move h ι y σ x).val = (Function.extend ι y 1 x).val * planar i j (σ x).val :=
  planar_turnSpin h _ _

theorem cond_planeReading {H F : (I → Spin N) → ℝ} (hH : PlaneReading i j H)
    (hF : PlaneReading i j F) : PlaneReading i j (cond h ι H F) := fun ω ω' hw => by
  have hm (y : L → Circle) (x : I) :
      planar i j (move h ι y ω x).val = planar i j (move h ι y ω' x).val := by
    rw [planar_move, planar_move, hw]
  simp only [cond, average, mass, hH _ _ (hm _), hF _ _ (hm _)]

end Weight

theorem contact_congr {s s' t t' : Spin N} (h1 : planar i j s.val = planar i j s'.val)
    (h2 : planar i j t.val = planar i j t'.val) : contact i j s t = contact i j s' t' := by
  rw [contact_eq, contact_eq, h1, h2]

theorem wedge_congr {s s' t t' : Spin N} (h1 : planar i j s.val = planar i j s'.val)
    (h2 : planar i j t.val = planar i j t'.val) : wedge i j s t = wedge i j s' t' := by
  rw [wedge_eq, wedge_eq, h1, h2]

/-- The part of the energy which reads the plane. -/
def planeEnergy (i j : Fin N) (β : ℝ) (m : ℕ) (ω : ↥(cube m) → Spin N) : ℝ :=
  ∑ b, β * contact i j (ω (left m b)) (ω (right m b))

theorem predict_eq_plane (h : i ≠ j) (F : (↥(cube m) → Spin N) → ℝ) (ω : ↥(cube m) → Spin N) :
    predict β h m F ω = cond h (site m) (planeEnergy i j β m) F ω := by
  refine cond_congr_steady h (site m) (K := fun ω => ∑ b, β *
    ⟪(spinProj i j (ω (left m b))).val, (spinProj i j (ω (right m b))).val⟫_ℝ) (fun y ω => ?_)
    (fun ω => ?_) ω
  · have hs (x : ↥(cube m)) : spinProj i j (move h (site m) y ω x) = spinProj i j (ω x) :=
      Subtype.ext (transverse_turnSpin h _ _)
    simp only [hs]
  · rw [energy, exchange, planeEnergy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_eq_contact h]
    ring

theorem predict_planeReading (h : i ≠ j) {F : (↥(cube m) → Spin N) → ℝ}
    (hF : PlaneReading i j F) : PlaneReading i j (predict β h m F) := fun ω ω' hw => by
  rw [predict_eq_plane, predict_eq_plane]
  refine cond_planeReading h (site m) (fun ω ω' hw => ?_) hF ω ω' hw
  exact Finset.sum_congr rfl fun b _ => by rw [contact_congr (hw _) (hw _)]

theorem reading_planeReading (h : i ≠ j) (Λ : ℝ) (a : ↥(touch m) → ℝ) :
    PlaneReading i j (reading (N := N) β h m Λ a) := fun ω ω' hw => by
  have hJ : PlaneReading i j (current (N := N) i j β m a) := fun ω ω' hw =>
    Finset.sum_congr rfl fun b _ => by rw [wedge_congr (hw _) (hw _)]
  have hJ2 : PlaneReading i j fun ω => current (N := N) i j β m a ω ^ 2 := fun ω ω' hw =>
    congrArg (· ^ 2) (hJ ω ω' hw)
  have hT : tension i j β m a ω = tension i j β m a ω' :=
    Finset.sum_congr rfl fun b _ => by rw [contact_congr (hw _) (hw _)]
  have hS : spread β h m a ω = spread β h m a ω' := by
    have h1 := predict_planeReading (β := β) h hJ ω ω' hw
    have h2 := predict_planeReading (β := β) h hJ2 ω ω' hw
    exact congrArg₂ (fun x y => x - y^2) h2 h1
  rw [reading, reading, hT, hS]

theorem abs_reading_le (h : i ≠ j) (hβ : 0 ≤ β) {Λ : ℝ} (hΛ : 0 ≤ Λ) {a : ↥(touch m) → ℝ}
    (ha : ∀ b, |a b| ≤ 1) (ω : ↥(cube m) → Spin N) :
    |reading β h m Λ a ω| ≤ 3 * β * m^3 + Λ := by
  have hT : |tension i j β m a ω| ≤ 3 * β * m^3 := by
    have hs : ∑ _b : ↥(touch m), β ≤ 3 * β * m^3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hc : ((touch m).card : ℝ) ≤ 3 * m^3 := by exact_mod_cast card_touch_le m
      nlinarith
    have hq := abs_edges_le (J := fun _ : ↥(touch m) => β) (c := fun b => a b ^ 2) (r := 1)
      (fun b => abs_contact_le h (ω (left m b)) (ω (right m b))) (fun _ => hβ) hs zero_le_one
      fun b => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (ha b)
    rwa [mul_one] at hq
  have hS := spread_nonneg (N := N) β h m a ω
  have h1 : 0 ≤ min (spread β h m a ω) Λ := le_min hS hΛ
  have h2 : min (spread β h m a ω) Λ ≤ Λ := min_le_right _ _
  have h3 := abs_le.mp hT
  rw [reading, abs_le]
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
