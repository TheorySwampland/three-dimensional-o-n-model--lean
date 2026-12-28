module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Definition

/-! Uniform approximation of the negative word transfers any finite
linear combination of the corresponding readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

open Mirror

variable {w : Word ι ρ} {F J : Word ι ρ → ℝ}
  {N : ℕ} {ε : ℝ} {c : Fin N → ℝ} {u : Fin N → Word (Fin 2) ρ}

def Controlled (H : PointSource.Collection ι) (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι)
    (w : Word ι ρ) (F : Word ι ρ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ {N : ℕ} {ε : ℝ} {c : Fin N → ℝ} {u : Fin N → Word (Fin 2) ρ},
    0 < ε → Approx H w ε c u σ τ →
      |F w - ∑ i, c i * F ((u i).map σ)| ≤ ε * C

theorem Controlled.add (hF : Controlled H σ τ w F) (hJ : Controlled H σ τ w J) :
    Controlled H σ τ w (fun z => F z + J z) := by
  obtain ⟨C,hC⟩ := hF
  obtain ⟨D,hD⟩ := hJ
  refine ⟨C+D, ?_⟩
  intro N ε c u hε ha
  simp only [mul_add, Finset.sum_add_distrib, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hC hε ha) (hD hε ha))

theorem Controlled.sub (hF : Controlled H σ τ w F) (hJ : Controlled H σ τ w J) :
    Controlled H σ τ w (fun z => F z - J z) := by
  obtain ⟨C,hC⟩ := hF
  obtain ⟨D,hD⟩ := hJ
  refine ⟨C+D, ?_⟩
  intro N ε c u hε ha
  simp only [mul_sub, Finset.sum_sub_distrib, mul_add]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hC hε ha) (hD hε ha))

theorem Controlled.mul (hF : Controlled H σ τ w F) (a : ℝ) :
    Controlled H σ τ w (fun z => a * F z) := by
  obtain ⟨C,hC⟩ := hF
  refine ⟨|a| * C, ?_⟩
  intro N ε c u hε ha
  simp only [mul_left_comm _ a, ← Finset.mul_sum, ← mul_sub, abs_mul]
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (hC hε ha) (abs_nonneg _)

theorem Controlled.sum {α : Type} [Fintype α] {f : α → Word ι ρ → ℝ}
    (h : ∀ a, Controlled H σ τ w (f a)) :
    Controlled H σ τ w (fun z => ∑ a, f a z) := by
  choose C hC using h
  refine ⟨∑ a, C a, ?_⟩
  intro N ε c u hε ha
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin N)), ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hC a hε ha)

def Approximable (H : PointSource.Collection ι) (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι)
    (w : Word ι ρ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (c : Fin N → ℝ) (u : Fin N → Word (Fin 2) ρ),
    Approx H w ε c u σ τ

theorem Controlled.zero (hF : Controlled H σ τ w F) (hd : Approximable H σ τ w)
    (hz : ∀ z : Word (Fin 2) ρ, F (z.map σ) = 0) : F w = 0 := by
  obtain ⟨C,hC⟩ := hF
  have ht : Tendsto (fun ε => ε * C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using he.mul_const C
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨N,c,u,ha⟩ := hd ε hε
  simpa only [hz, mul_zero, Finset.sum_const_zero, sub_zero] using hC hε ha

theorem Controlled.eq (hF : Controlled H σ τ w F) (hJ : Controlled H σ τ w J)
    (hd : Approximable H σ τ w)
    (he : ∀ z : Word (Fin 2) ρ, F (z.map σ) = J (z.map σ)) : F w = J w :=
  sub_eq_zero.mp ((hF.sub hJ).zero hd fun z => sub_eq_zero.mpr (he z))

theorem reading_error (hε : 0 < ε) (ha : Approx H w ε c u σ τ) (P : Positive σ τ ρ) :
    |Mirror.error H w c u P| ≤ ε * Real.sqrt (gram H P P) := by
  have he := Real.sqrt_le_sqrt (ha.one P)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε.le] at he

theorem controlled_reading (H : PointSource.Collection ι)
    (w : Word ι ρ) (P : Positive σ τ ρ) :
    Controlled H σ τ w (B H P) :=
  ⟨_, fun hε ha => reading_error hε ha P⟩

def prepend (P : Positive σ τ ρ) {a : ι}
    (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ)
    (hx : ρ < x 0 ∧ x ∉ Set.range P.point) : Positive σ τ ρ where
  length := P.length + 1
  label := Fin.cons a P.label
  point := Fin.cons x P.point
  distinct := Fin.cons_injective_iff.mpr ⟨hx.2,P.distinct⟩
  above := by
    intro i
    cases i using Fin.cases
    · exact hx.1
    · exact P.above _
  known := by
    intro i
    cases i using Fin.cases
    · exact ha
    · exact P.known _

def vacant (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) (ρ : ℝ) : Positive σ τ ρ where
  length := 0
  label := Fin.elim0
  point := Fin.elim0
  distinct := Function.injective_of_subsingleton _
  above := fun i => Fin.elim0 i
  known := fun i => Fin.elim0 i

def reading (H : PointSource.Collection ι) (P : Positive σ τ ρ)
    (a : ι) (x : Point 2) (w : Word ι ρ) : ℝ :=
  H (P.length + w.length + 1) (Fin.cons a (Fin.append P.label w.label))
    (Fin.cons x (Fin.append P.point w.point))

private theorem reading_cast (H : PointSource.Collection ι) (h : k = m)
    (l : Fin m → ι) (y : Config 2 m) :
    H k (l ∘ Fin.cast h) (y ∘ Fin.cast h) = H m l y := by
  subst k
  rfl

theorem B_prepend (H : PointSource.Collection ι) (P : Positive σ τ ρ) {a : ι}
    (ha : a ∈ Set.range σ ∨ a ∈ Set.range τ) (hx : ρ < x 0 ∧ x ∉ Set.range P.point)
    (w : Word ι ρ) : B H (prepend P ha hx) w = reading H P a x w := by
  simp only [B,prepend, Fin.append_cons]
  exact reading_cast H _ _ _

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
