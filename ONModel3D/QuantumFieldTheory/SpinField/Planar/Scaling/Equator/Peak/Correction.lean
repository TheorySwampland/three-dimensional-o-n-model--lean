module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Tail
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Pass from actual corrected values on varying intervals to the
limiting potential at fixed fields. The empty inner interval is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The normalizing amplitude includes the error of the actual outer interval. -/
def amplitude (b : ℝ → ℝ) (t₀ β ν L R t : ℝ) : ℝ :=
  exponential b t₀ ν t + sigma β ν L R t

/-- Bounds and limiting values of the actual correction. The values may
depend on both outer endpoints. No limit of the amplitude is assumed. -/
structure Correction (Y : ℝ → X) (F O : Set X) (m : X → ℝ) (b : ℝ → ℝ) (t₀ : ℝ) where
  β : ℝ
  ν : ℝ
  B : ℝ
  M : ℝ
  T : ℝ
  D : ℝ
  G : ℝ → ℝ → ℕ → ℝ
  power : 0 < β
  rate : 0 < ν
  nonneg : ∀ s ≥ t₀, 0 ≤ b s
  bound : ∀ s ≥ t₀, b s ≤ B
  vanish : ∀ (t : ℕ → ℕ) (P : X), P ∈ F → Tendsto t atTop atTop →
    Tendsto (fun i => Y (t i)) atTop (𝓝 P) →
    ∀ u : ℕ → ℝ, (∃ A : ℝ, ∀ i, |u i| ≤ A) →
      Tendsto (fun i => b ((t i : ℝ) + u i)) atTop (𝓝 0)
  bounded : ∀ (L R : ℝ), T ≤ L → (∀ s ∈ Icc L R, Y s ∈ O) →
    ∀ j : ℕ, D ≤ (j : ℝ) - L → D ≤ R - j → |G L R j| ≤ M
  value : ∀ (t : ℕ → ℕ) (L R : ℕ → ℝ) (P : X), P ∈ F →
    Tendsto L atTop atTop → (∀ᶠ i in atTop, ∀ s ∈ Icc (L i) (R i), Y s ∈ O) →
    Tendsto (fun i => (t i : ℝ) - L i) atTop atTop →
    Tendsto (fun i => R i - (t i : ℝ)) atTop atTop →
    Tendsto (fun i => Y (t i)) atTop (𝓝 P) →
    Tendsto (fun i => G (L i) (R i) (t i)) atTop (𝓝 (m P))

variable {Y : ℝ → X} {F O : Set X} {m : X → ℝ} {b : ℝ → ℝ} {t₀ c A : ℝ}

/-- The right boundary error is charged at the reading time, one
mesh step past the last summand. -/
structure Increment (E : Correction Y F O m b t₀) (c A : ℝ) : Prop where
  gain : 0 < c
  loss : 0 ≤ A
  estimate : ∀ (L R : ℝ), E.T ≤ L → (∀ s ∈ Icc L R, Y s ∈ O) →
    ∀ p r : ℕ, p ≤ r → E.D ≤ (p : ℝ) - L → E.D ≤ R - r →
      c * squares (amplitude b t₀ E.β E.ν L R) p r ≤ E.G L R r - E.G L R p +
        A * (squares (sigma E.β E.ν L R) p r +
          exponential b t₀ E.ν p ^ 2 + exponential b t₀ E.ν r ^ 2)

variable {E : Correction Y F O m b t₀}

private theorem limsup_gain {u v : ℕ → ℝ} {x : ℝ} (hc : 0 < c) (hu : ∀ i, 0 ≤ u i)
    (hv : Tendsto v atTop (𝓝 x)) (h : ∀ᶠ i in atTop, c * u i ≤ v i) :
    0 ≤ c * limsup u atTop ∧ c * limsup u atTop ≤ x := by
  have hm : ∀ᶠ i in atTop, u i ≤ v i / c := h.mono fun _ hi => (le_div_iff₀' hc).mpr hi
  have ht := hv.div_const c
  have hb := ht.isBoundedUnder_le
  exact ⟨mul_nonneg hc.le (le_limsup_of_frequently_le (Frequently.of_forall hu) (hb.mono_le hm)),
    (le_div_iff₀' hc).mp ((limsup_le_limsup hm (isCoboundedUnder_le_of_le atTop hu)
      hb).trans_eq ht.limsup_eq)⟩

/-- Quantitative endpoint inequality. Neither the length of the inner
interval nor the integral of the absolute speed has a prescribed bound. -/
theorem Increment.endpoint (h : Increment E c A)
    (p r : ℕ → ℕ) (L R : ℕ → ℝ) (P Q : X) (hP : P ∈ F) (hQ : Q ∈ F)
    (hL : Tendsto L atTop atTop)
    (hO : ∀ᶠ i in atTop, p i ≤ r i ∧ ∀ s ∈ Icc (L i) (R i), Y s ∈ O)
    (hl : Tendsto (fun i => (p i : ℝ) - L i) atTop atTop)
    (hr : Tendsto (fun i => R i - (r i : ℝ)) atTop atTop)
    (hp : Tendsto (fun i => Y (p i)) atTop (𝓝 P))
    (hq : Tendsto (fun i => Y (r i)) atTop (𝓝 Q)) :
    let S := fun i => squares (amplitude b t₀ E.β E.ν (L i) (R i)) (p i) (r i)
    0 ≤ c * limsup S atTop ∧ c * limsup S atTop ≤ m Q - m P := by
  have hpr := hO.mono fun _ hi => hi.1
  have ho := hO.mono fun _ hi => hi.2
  have ht : Tendsto p atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hL.eventually_ge_atTop n, hl.eventually_ge_atTop 0] with i hi hj
    exact Nat.cast_le.mp (hi.trans (sub_nonneg.mp hj))
  have hu := tendsto_atTop_mono' atTop hpr ht
  have hl' : Tendsto (fun i => (r i : ℝ) - L i) atTop atTop :=
    tendsto_atTop_mono' atTop (hpr.mono fun _ hi => sub_le_sub_right (Nat.cast_le.mpr hi) _) hl
  have hr' : Tendsto (fun i => R i - (p i : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (hpr.mono fun _ hi => sub_le_sub_left (Nat.cast_le.mpr hi) _) hr
  have hgp := E.value p L R P hP hL ho hl hr' hp
  have hgq := E.value r L R Q hQ hL ho hl' hr hq
  have hep := tendsto_exponential E.rate E.nonneg E.bound (t := fun i => p i)
    (E.vanish p P hP ht hp)
  have heq := tendsto_exponential E.rate E.nonneg E.bound (t := fun i => r i)
    (E.vanish r Q hQ hu hq)
  have he := tendsto_squares_sigma E.power E.rate ht hpr hl hr
  have hv := (hgq.sub hgp).add (((he.add (hep.pow 2)).add (heq.pow 2)).const_mul A)
  simp only [zero_pow (Nat.succ_ne_zero 1), add_zero, mul_zero] at hv
  refine limsup_gain h.gain (fun i => squares_nonneg _ _ _) hv ?_
  filter_upwards [hO, hL.eventually_ge_atTop E.T, hl.eventually_ge_atTop E.D,
    hr.eventually_ge_atTop E.D] with i hi hT h₁ h₂
  exact h.estimate _ _ hT hi.2 _ _ hi.1 h₁ h₂

theorem Increment.nondecreasing (h : Increment E c A) : Nondecreasing Y F O m := by
  intro p r L R P Q hP hQ hL hO hl hr hp hq
  obtain ⟨h₁, h₂⟩ := h.endpoint p r L R P Q hP hQ hL hO hl hr hp hq
  exact sub_nonneg.mp (h₁.trans h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
