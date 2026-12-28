module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Update

/-! A bounded wall proxy and the finite family of observations that can see it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open StatisticalMechanics.FixedCenter.Five.Heat
open MeasureTheory hiding pdf

variable {Ω I ι : Type} [MeasurableSpace Ω] [Fintype ι]

/-- A finite collection of real reports. Distances are integer lattice
distances. Several colors or several copies may use the same site. -/
structure Frame (Ω I ι : Type) [MeasurableSpace Ω] where
  d : I → I → ℕ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  agree : I → Ω → Ω → Prop
  spin : I → Fin 2 → Ω → ℝ
  test : ∀ x c, Test (spin x c) 1
  local_spin : ∀ x σ τ, agree x σ τ → ∀ c, spin x c σ = spin x c τ
  site : ι → I
  color : ι → Fin 2
  amp : ι → ℝ

namespace Frame

variable (T : Frame Ω I ι)

def Away (x : I) (r : ℕ) (X : Ω → ℝ) : Prop :=
  ∀ σ τ, (∀ y, r < T.d x y → T.agree y σ τ) → X σ = X τ

def Inside (x : I) (r : ℕ) (X : Ω → ℝ) : Prop :=
  ∀ σ τ, (∀ y, T.d x y ≤ r → T.agree y σ τ) → X σ = X τ

/-- A noiseless conditional prediction at a wall. The estimate concerns
arbitrary bounded tests supported outside the closed inner cube. -/
def Wall (μ : Measure Ω) (G : ℕ → ℝ) (x : I) (r : ℕ) : Prop :=
  ∀ c : Fin 2, ∃ V : Ω → ℝ, Test V (G r) ∧ T.Inside x (r+1) V ∧
    ∀ {Y : Ω → ℝ} {B : ℝ}, Test Y B → T.Away x r Y →
      (∫ ω, T.spin x c ω * Y ω ∂μ) = ∫ ω, V ω * Y ω ∂μ

def channel (k : ι) : Ω → ℝ := T.spin (T.site k) (T.color k)

def table (A : Finset ι) (σ : Ω) (k : ι) : ℝ := by
  classical
  exact if k ∈ A then T.amp k * T.channel k σ else 0

omit [Fintype ι] in
theorem table_meas (A : Finset ι) : Measurable (T.table A) := by
  classical
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ A
  · simp only [table, ite_eq_left hk]
    exact measurable_const.mul (T.test _ _).meas
  simp only [table, ite_eq_right hk]
  exact measurable_const

omit [Fintype ι] in
theorem update (A : Finset ι) [DecidableEq ι] {k : ι} (hk : k ∈ A) :
    Update (T.table (A.erase k)) (T.table A) k (T.channel k) (T.amp k) where
  before := T.table_meas _
  after := T.table_meas _
  test := T.test _ _
  old ω := by simp [table]
  new ω := by simp [table,hk]
  same ω j hj := by simp [table,hj]

omit [Fintype ι] in
theorem table_away {x : I} {r : ℕ} {A : Finset ι} (h : ∀ k ∈ A, r < T.d x (T.site k))
    {σ τ : Ω} (he : ∀ y, r < T.d x y → T.agree y σ τ) :
    T.table A σ = T.table A τ := by
  classical
  funext k
  by_cases hk : k ∈ A
  · simp [table,hk,channel,T.local_spin _ _ _ (he _ (h k hk))]
  simp [table,hk]

variable {T} {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : I}
    {r R t : ℕ} {X Y : Ω → ℝ} {C : ℝ} {A : Finset ι}

omit [Fintype ι] in
theorem Away.mul (hx : T.Away x r X) (hy : T.Away x r Y) :
    T.Away x r (fun ω => X ω * Y ω) :=
  fun _ _ he => congrArg₂ (· * ·) (hx _ _ he) (hy _ _ he)

omit [Fintype ι] in
theorem Away.inner (h : T.Away x R X) (he : T.d x y + r ≤ R) : T.Away y r X := by
  intro σ τ e
  apply h σ τ
  exact fun z hz => e z (by have := T.triangle x y z; omega)

omit [Fintype ι] in
theorem Inside.separated (h : T.Inside x t X) (he : t + r < T.d x y) :
    T.Away y r X := by
  intro σ τ e
  apply h σ τ
  intro z hz
  apply e
  have hh := T.triangle x z y
  rw [T.symm z y] at hh
  omega

theorem replace_mean (hy : Test Y C) (c : Fin 2)
    (hw : ∀ {F : Ω → ℝ} {M : ℝ}, Test F M → T.Away x r F →
      (∫ ω, T.spin x c ω * F ω ∂μ) = ∫ ω, X ω * F ω ∂μ)
    (he : T.Away x r Y) (ha : ∀ k ∈ A, r < T.d x (T.site k)) (z : ι → ℝ) :
    mean μ (T.table A) (fun ω => T.spin x c ω * Y ω) z =
      mean μ (T.table A) (fun ω => X ω * Y ω) z := by
  have hp : Test (fun ω => pdf 1 (T.table A ω) z) (pdf 1 (0 : ι → ℝ) 0) :=
    ⟨measurable_pdf_left (T.table_meas _) _ _,fun ω =>
      (abs_of_nonneg (pdf_nonneg _ _ _)).le.trans (pdf_le _ _ _)⟩
  have hd := hw (hy.mul hp) (he.mul (fun σ τ h => congrArg
    (fun w => pdf 1 w z) (T.table_away ha h)))
  rw [mean,mean,integral_post μ (T.table_meas _) zero_lt_one,
    integral_post μ (T.table_meas _) zero_lt_one]
  simp only [mul_assoc,hd]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
