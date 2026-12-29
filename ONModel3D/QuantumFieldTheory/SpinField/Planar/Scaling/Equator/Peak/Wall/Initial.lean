module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Physical

/-! # The starting free wall in the three physical comparisons

The fixed-law observations, records, and corrected steps all use
one selected vector. At a step the two endpoint allowances are kept
in the original size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw vector signal_nonneg)
open Speed (spacing exponential error)
open Set MeasureTheory
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β ν r K : ℝ} {T : Template (Discrete.signal V)}
    {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X} {m : X → ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}

/-- Quantities measured on a common table, including the exact
component read by the mirror. -/
structure Table (V : ℝ → Raw) (T : Template (Discrete.signal V))
    (α κ ξ t₀ K : ℝ) : Prop where
  alpha : 0 < α
  kappa : 0 < κ
  power : 0 < ξ
  unit : ξ < 1
  room : ξ < 1/200 * (α/20) * κ
  compare : Ward.ChangeBound V t₀ α κ ξ
  bounded : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V s σ i j)
  cap : ∀ s ≥ t₀, Discrete.signal V s ≤ K
  factor : T.A = 3
  component : ∀ t, ∃ j, T.X t = vector (spacing t) (V t) j

variable (h : Table V T α κ ξ t₀ K)
include h

theorem Table.fixed (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, ∀ᶠ t in atTop, prediction (T.X t) (initial r t) ≤ C := by
  refine ⟨((21/20)/r)^4 * (K+1),?_⟩
  filter_upwards [price_on_ratio h.alpha h.kappa (half_pos h.power) (half_lt_self h.power)
    h.unit h.room h.compare h.bounded hr.1 hr.2.le,
    eventually_ge_atTop (0:ℝ)] with t ht ht₀
  have hu : initial r t ≤ terminal t :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hr.2.le)
  obtain ⟨hs,_,_,hw⟩ := ht _ le_rfl hu
  obtain ⟨j,hj⟩ := h.component t
  rw [hj]
  exact (hw j).trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.cap _ hs) (Speed.error_le_one ht₀ _))
    (pow_nonneg (div_nonneg (by norm_num) hr.1.le) _))

/-- The fixed-wall input reduces to a single physical mirror limit. -/
theorem Table.atFixed (hm : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∀ P ∈ F, Tendsto (Y ∘ t) atTop (𝓝 P) →
    ∀ u ∈ Ioo (0:ℝ) 1, Tendsto (fun i => Shell.mirror μ (T.X (t i)) (initial u (t i)))
      atTop (𝓝 0)) : AtFixed μ T Y F :=
  ⟨fun _ ht _ _ _ _ hu => (h.fixed hu).imp fun _ hl => ht.eventually hl,hm⟩

/-- The same estimate holds for moving normalizations on a chosen
subsequence. It is uniform in the rates, including rates approaching zero. -/
theorem Table.initial_wall (hβ : 0 < β) (hβξ : β < ξ) (hr : r ∈ Ioc (0:ℝ) (1/4))
    {t a ρ : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hρ : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hp : ∀ᶠ i in atTop, exponential (Discrete.signal V) t₀ (ρ i) (t i) ≤ 2 * a i)
    (he : ∀ᶠ i in atTop, error β (t i) ≤ a i) :
    ∀ᶠ i in atTop, prediction (T.X (t i)) (initial r (t i)) ≤ T.A * a i / r ^ 5 := by
  filter_upwards [ht.eventually (peak_price h.alpha h.kappa hβ hβξ h.unit h.room
    h.compare h.bounded h.cap hr.1 hr.2),hρ,hp,he] with i hw hu hpeak herr
  have hn : initial r (t i) ≤ terminal (t i) :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (hr.2.trans (by norm_num)))
  obtain ⟨j,hj⟩ := h.component (t i)
  rw [hj,h.factor]
  exact hw _ le_rfl hn (ρ i) _ hu.1 hu.2 hpeak herr j

/-- At a sampled step the full amplitude pays for the wall prediction
without dropping either boundary term. -/
theorem Table.step {E : Correction Y F O m (Discrete.signal V) t₀}
    (hβξ : E.β < ξ) (hr : r ∈ Ioc (0:ℝ) (1/4)) {x : ℕ → Sample}
    (hx : ∀ i, Sample.Valid E (x i))
    (ht : Tendsto (Sample.depth ∘ x) atTop atTop) :
    ∀ᶠ i in atTop, prediction (T.X (x i).j) (initial r (x i).j) ≤
      T.A * Sample.size E (x i) / r ^ 5 := by
  have hj : Tendsto (fun i => ((x i).j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hx i).depth_le) ht
  refine h.initial_wall E.power hβξ hr (a := Sample.size E ∘ x)
    (ρ := Sample.ν ∘ x) hj (Eventually.of_forall fun i => ⟨(hx i).1.1,(hx i).2.1⟩) ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    refine (le_add_of_nonneg_right (sigma_pos _ _ _ _ _).le).trans
      (le_mul_of_one_le_left (hx i).size_pos.le one_le_two)
  · refine Eventually.of_forall fun i => ?_
    exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans
      (le_add_of_nonneg_left (Speed.exponential_nonneg (hx i).1.1.le E.nonneg E.bound _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
