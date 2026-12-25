module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Definition

/-! The finite-graph statements behind summable/contact.md (1): the comparison of the
contact with the deficit, contact.md (3) and (4) before the summation over the sites
together with plateau/affinity.md (2), and the spectral bounds of plateau/row.md (1)
and plateau/tilted.md (2), (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory
open LayerBridge.Capacity (exchange)

variable {N : ℕ+}

/-- The bound of the second moment of the reading, plateau/tilted.md (1), (2), for
arbitrary amplitudes chosen separately for every pair of sites. -/
def spread {I : Type*} (μ : Measure (I → Spin N)) (i j k : Fin N) (S : Finset I) (f : I → ℝ)
    (t : ℝ) (a : Fin 4 → I → I → ℝ) (x y : I) : ℝ :=
  core μ i j k S f 4 (a 0 x y) 0 x y / a 0 x y ^ 2 +
    core μ i j k S f 4 (a 1 x y) t x y / a 1 x y ^ 2 +
    t ^ 2 * core μ i j k S f 4 (a 2 x y) t x y / a 2 x y ^ 4 +
    t ^ 4 * core μ i j k S f 4 (a 3 x y) t x y / a 3 x y ^ 6

/-- The contact against the deficit for one law, one window and one field. -/
def Dominated {I : Type*} (C : ℝ) (μ : Measure (I → Spin N)) (i j k : Fin N) (S : Finset I) : Prop :=
  ∀ f : I → ℝ, (∀ x, 0 ≤ f x) → ∀ B : Finset I, ∀ t : ℝ, 0 < t →
    ∀ a : Fin 4 → I → I → ℝ, (∀ r x y, 0 < a r x y) →
    t ^ 2 * max 0 (touch μ i j S f B - 50 * t ^ 2 * leak μ i j S f B) ^ 2 ≤
      C * deficit μ i j S f * ∑ x ∈ B, ∑ y ∈ B, spread μ i j k S f t a x y

/-- The contact comparison on all finite ferromagnetic graphs with one constant. -/
def Split (N : ℕ+) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (I E : Type) [Fintype I] [Fintype E] (u v : E → I) (J : E → ℝ),
    (∀ e, 0 ≤ J e) → ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ∀ S : Finset I,
      Dominated C (gibbs (N := N) (exchange u v J)) i j k S

/-- A window of the scale `R`, of height `M * R ^ (-5/2)` in the box of radius `M * R`. -/
structure IsWindow (M R : ℕ) (f : Site → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  height : ∀ x, f x ≤ M / √R ^ 5
  support : ∀ x, x ∉ box (M * R) → f x = 0

/-- The spectral bounds for one law: positivity, the bounds in a field of plateau/row.md (1),
and the bound of the masses, plateau/tilted.md (2), (5). -/
structure Bounds {I : Type*} (C : ℝ) (μ : Measure (I → Spin N)) (i j k : Fin N)
    (S : Finset I) : Prop where
  kernel_nonneg : ∀ x y, 0 ≤ kernel μ i j x y
  reach_nonneg : ∀ f : I → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ reach μ i j S f x
  loss_nonneg : ∀ f : I → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ loss μ i j S f x
  touch_le : ∀ f : I → ℝ, (∀ x, 0 ≤ f x) → ∀ B : Finset I,
    touch μ i j S f B ≤ ∑ x ∈ B, reach μ i j S f x ^ 4
  lateral_nonneg : ∀ f : I → ℝ, (∀ x, 0 ≤ f x) → ∀ t : ℝ, 0 ≤ t → ∀ x y,
    0 ≤ lateral μ i j S f t x y
  lateral_row : ∀ f : I → ℝ, (∀ x, 0 ≤ f x) → ∀ t : ℝ, 0 ≤ t → ∀ x,
    ∑ y ∈ S, lateral μ i j S f t x y * f y ≤ reach μ i j S f x
  lateral_le : ∀ f : I → ℝ, (∀ x, 0 ≤ f x) → ∀ t : ℝ, 0 ≤ t → ∀ x y,
    lateral μ i j S f t x y ≤ C * (kernel μ i j x y +
      t ^ 2 * (reach μ i j S f x * reach μ i j S f y))
  core_lateral : ∀ f : I → ℝ, (∀ x, 0 ≤ f x) → ∀ a t : ℝ, 0 < a → 0 ≤ t → ∀ x y,
    core μ i j k S f 4 a t x y ≤ C * (lateral μ i j S f t x y +
      a ^ 2 * (reach μ i j S f x + reach μ i j S f y) ^ 2) ^ 4

/-- The spectral bounds on all finite ferromagnetic graphs with one constant. -/
def Spectral (N : ℕ+) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (I E : Type) [Fintype I] [Fintype E] (u v : E → I) (J : E → ℝ),
    (∀ e, 0 ≤ J e) → ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ∀ S : Finset I,
      Bounds C (gibbs (N := N) (exchange u v J)) i j k S

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
