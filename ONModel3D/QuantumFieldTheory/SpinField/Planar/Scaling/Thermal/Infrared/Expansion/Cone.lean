module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Tangent

/-! A cone of exterior readings with nonnegative lattice
coefficients. Membership is checked only by bounded tests on one
dyadic sphere at a time. Smearing, clipping and passage to point
observations can be done inside this cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Stress.Insertion.Radial hiding Band
open Correlation (tick tick_unit tick_add)
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ J p : ℝ}
    {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Space G Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {u : ℕ → Space G Δ} {φ : ℕ → ℕ}

variable {x y : Space G Δ}

/-- Regularizing test functions can depend on the radius. -/
def Admissible (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ)
    (x : Space G Δ) : Prop :=
  ∀ j : ℕ, ∀ ε > (0:ℝ), ∃ A, ‖f A-x‖ < ε ∧ ∀ᶠ i in atTop, -ε ≤ R j i A

theorem Admissible.closed {ι : Type*} {l : Filter ι} [l.NeBot]
    {v : ι → Space G Δ} (hv : Tendsto v l (𝓝 x))
    (h : ∀ᶠ i in l, Admissible f R (v i)) : Admissible f R x := by
  intro j ε hε
  have he := half_pos hε
  obtain ⟨i,hi,hd⟩ := (h.and (Metric.tendsto_nhds.mp hv _ he)).exists
  obtain ⟨A,hA,hr⟩ := hi j _ he
  refine ⟨A,?_,hr.mono fun _ hh => (neg_le_neg (half_le_self hε.le)).trans hh⟩
  rw [dist_eq_norm] at hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v i) _).trans_lt
    ((add_lt_add hA hd).trans_eq (add_halves ε))

theorem Admissible.positive (h : Admissible f R x) (hr : Represents f R φ u)
    (hφ : StrictMono φ) (j : ℕ) : 0 ≤ ⟪u j,x⟫_ℝ := by
  by_contra! hn
  let ε := -⟪u j,x⟫_ℝ / (‖u j‖+2)
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  obtain ⟨A,hA,ha⟩ := h j ε he
  have hl := ge_of_tendsto (hr j A) (hφ.tendsto_atTop.eventually ha)
  have hb := (le_abs_self _).trans ((abs_real_inner_le_norm (u j) (f A - x)).trans
    (mul_le_mul_of_nonneg_left hA.le (norm_nonneg _)))
  rw [inner_sub_right] at hb
  have ht : ε * (‖u j‖+2) = -⟪u j,x⟫_ℝ := div_mul_cancel₀ _ (by positivity)
  linarith only [hb,ht,hl,he]

def Tangential (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ)
    (x : Space G Δ) (b : Space G Δ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ v w : Space G Δ,
    (∀ z, |⟪z,v⟫_ℝ - b z| ≤ ε * ‖z‖) ∧
    ∀ t : ℝ, Admissible f R (x + (2*t) • v + t^2 • w)

variable {b : Space G Δ → ℝ}

theorem Tangential.read (h : Tangential f R x b)
    (hy : ∀ z, Admissible f R z → 0 ≤ ⟪y,z⟫_ℝ) :
    Wedge.Tangent ⟪y,x⟫_ℝ (b y) := by
  intro ε he
  obtain ⟨v,w,hv,hw⟩ := h (ε/(‖y‖+1)) (by positivity)
  refine ⟨⟪y,v⟫_ℝ,⟪y,w⟫_ℝ,(hv y).trans_lt ?_,fun t => ?_⟩
  · exact (mul_lt_mul_of_pos_left (lt_add_one _) (by positivity : 0 < ε/(‖y‖+1))).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have ht := hy _ (hw t)
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right] at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
