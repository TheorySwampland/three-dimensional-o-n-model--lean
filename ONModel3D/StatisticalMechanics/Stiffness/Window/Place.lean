module

public import ONModel3D.StatisticalMechanics.Stiffness.Window.Exterior
public import ONModel3D.StatisticalMechanics.Stiffness.Window.Orbit
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Local

/-! The energy of finitely many cube functions placed at arbitrary positions.
Only a bounded number of placed cubes meets a fixed region, uniformly in the
number of positions, so a small multiple of this energy almost preserves the
resampling identity at every position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open MeasureTheory PhaseDiagram
open FixedCenter.Large.Angle (cube chart card_cube)

variable {N : ℕ+} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  {Λ S : Finset Site} {m : ℕ} {Θ : Type}

omit [Fintype T] in
theorem continuous_chart (p : Site →+ T) (m : ℕ) (z : T) :
    Continuous fun η : PeriodicConfig N T => η ∘ chart p m z :=
  continuous_pi fun y => continuous_apply (chart p m z y)

/-- The sum of the cube functions `Y (τ z)` at the positions `z ∈ P`, times `s`. -/
def load (Y : Θ → C(↥(cube m) → Spin N, ℝ)) (p : Site →+ T) (P : Finset T) (τ : T → Θ)
    (s : ℝ) : C(PeriodicConfig N T, ℝ) :=
  ⟨fun η => s * ∑ z ∈ P, Y (τ z) (η ∘ chart p m z), continuous_const.mul
    (continuous_finsetSum _ fun z _ => (Y (τ z)).continuous.comp (continuous_chart p m z))⟩

variable {Y : Θ → C(↥(cube m) → Spin N, ℝ)} {A s : ℝ}

omit [Fintype T] in
/-- Up to a bounded part the shifted energy does not read a given region. -/
theorem exists_exterior_load (hA : ∀ θ ω, |Y θ ω| ≤ A) (hs : 0 ≤ s) (P : Finset T) (τ : T → Θ)
    (x : T) (Λ : Finset Site) : ∃ O : PeriodicConfig N T → ℝ, Continuous O ∧
      DependsOn O (p '' (Λ : Set Site))ᶜ ∧ ∀ η, |shiftLoad (-x) (load Y p P τ s) η - O η| ≤
        s * (((m^3 * Λ.card : ℕ) : ℝ) * A) := by
  classical
  let Q (z : T) : Prop := ∃ y : ↥(cube m), ∃ d ∈ Λ, -x + chart p m z y = p d
  let f (z : T) (η : PeriodicConfig N T) : ℝ := Y (τ z) (torusShift (-x) η ∘ chart p m z)
  have hf (z : T) : Continuous (f z) := (Y (τ z)).continuous.comp
    ((continuous_chart p m z).comp (continuous_torusShift N (-x)))
  refine ⟨fun η => s * ∑ z ∈ P.filter fun z => ¬Q z, f z η,
    continuous_const.mul (continuous_finsetSum _ fun z _ => hf z), fun η ξ he => ?_, fun η => ?_⟩
  · refine congrArg (s * ·) (Finset.sum_congr rfl fun z hz => ?_)
    refine congrArg (Y (τ z)) (funext fun y => he _ fun ⟨d, hd, h⟩ => ?_)
    exact (Finset.mem_filter.mp hz).2 ⟨y, d, hd, h.symm⟩
  · have hsum : shiftLoad (-x) (load Y p P τ s) η - s * ∑ z ∈ P.filter fun z => ¬Q z, f z η =
        s * ∑ z ∈ P.filter Q, f z η := by
      have h := Finset.sum_filter_add_sum_filter_not P Q fun z => f z η
      change s * ∑ z ∈ P, f z η - _ = _
      rw [← h]
      ring
    have hc : (P.filter Q).card ≤ m^3 * Λ.card := by
      have h1 : P.filter Q ⊆ ((Finset.univ : Finset ↥(cube m)) ×ˢ Λ).image
          fun q => x + p q.2 - p q.1.val := fun z hz => by
        obtain ⟨y, d, hd, h⟩ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_image.mpr ⟨(y, d), Finset.mem_product.mpr ⟨Finset.mem_univ _, hd⟩, ?_⟩
        dsimp only
        rw [← h, chart]
        abel
      refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
      rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, card_cube]
    rw [hsum, abs_mul, abs_of_nonneg hs]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hs
    have h2 := Finset.sum_le_card_nsmul (P.filter Q) (fun z => |f z η|) A fun z _ => hA _ _
    rw [nsmul_eq_mul] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ?_)
    exact (abs_nonneg _).trans (hA (τ x) fun _ => η x)

/-- The resampling identity at an arbitrary position under a placed energy. -/
theorem abs_integral_defect_load_le (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (F : C(Pattern N S, ℝ)) (hA : ∀ θ ω, |Y θ ω| ≤ A) (hs : 0 ≤ s) (P : Finset T) (τ : T → Θ)
    (x : T) : |∫ η, defect β Λ F (extendPeriod p (torusShift x η))
        ∂(loadLaw β p (load Y p P τ s)).toMeasure| ≤
      2 * ‖observe F‖ * (Real.exp (s * (((m^3 * Λ.card : ℕ) : ℝ) * A)) - 1) := by
  obtain ⟨O, hO, ho, hd⟩ := exists_exterior_load (p := p) hA hs P τ x Λ
  rw [integral_loadLaw_shift β p _ x (F := fun η => defect β Λ F (extendPeriod p η))
    ((defect β Λ F).continuous.comp (continuous_extendPeriod N p))]
  exact abs_integral_defect_le hp F _ hO ho hd

/-- The averaged state almost satisfies the resampling identity. -/
theorem abs_integral_defect_orbit_le (hp : Set.InjOn p (↑(neighborhood Λ ∪ S) : Set Site))
    (F : C(Pattern N S, ℝ)) (hA : ∀ θ ω, |Y θ ω| ≤ A) (hs : 0 ≤ s) (P : Finset T) (τ : T → Θ) :
    |∫ σ, defect β Λ F σ ∂(orbitState p (loadLaw β p (load Y p P τ s))).toMeasure| ≤
      2 * ‖observe F‖ * (Real.exp (s * (((m^3 * Λ.card : ℕ) : ℝ) * A)) - 1) := by
  have hT : (0:ℝ) < Fintype.card T := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  rw [integral_orbitState p _ (defect β Λ F).continuous, abs_mul, abs_of_pos (inv_pos.mpr hT),
    inv_mul_le_iff₀ hT]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset T) _ _ fun x _ =>
    abs_integral_defect_load_le (β := β) hp F hA hs P τ x
  rwa [Finset.card_univ, nsmul_eq_mul] at h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end
