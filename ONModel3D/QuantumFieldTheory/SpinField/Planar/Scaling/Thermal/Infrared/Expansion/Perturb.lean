module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Lift

/-! Only the linear coefficient is required to approach its
point value. The quadratic coefficient can depend on the accuracy of
the approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Stress.Insertion.Radial hiding Band
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Space G Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {x y : Space G Δ} {m n : ℕ → ℕ → ℝ}

def Perturb (f : F →ₗ[ℝ] Space G Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ)
    (x y : Space G Δ) : Prop :=
  ∀ ε > (0:ℝ), ∃ v w : Space G Δ, ‖v-y‖ ≤ ε ∧
    ∀ t : ℝ, Admissible f R (x + (2*t) • v + t^2 • w)

namespace Perturb

theorem read (h : Perturb f R x y) :
    Tangential f R x (fun z => ⟪z,y⟫_ℝ) := by
  intro ε he
  obtain ⟨v,w,hv,hw⟩ := h _ he
  refine ⟨v,w,fun z => ?_,hw⟩
  rw [← inner_sub_right,mul_comm ε]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

theorem smul (h : Perturb f R x y) (a : ℝ) : Perturb f R x (a • y) := by
  intro ε he
  let δ := ε/(|a|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨v,w,hv,hw⟩ := h δ hd
  refine ⟨a • v,a^2 • w,?_,fun t => ?_⟩
  · rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
  rw [smul_smul,smul_smul,mul_assoc,← mul_pow]
  exact hw (t*a)

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → Space G Δ}
    (hv : Tendsto v l (𝓝 y))
    (h : ∀ᶠ i in l, ∃ w, ∀ t : ℝ, Admissible f R
      (x + (2*t) • v i + t^2 • w)) : Perturb f R x y := by
  intro ε he
  obtain ⟨i,hi,w,hw⟩ := ((Metric.tendsto_nhds.mp hv _ he).and h).exists
  rw [dist_eq_norm] at hi
  exact ⟨v i,w,hi.le,hw⟩

theorem pass {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v w : ι → Space G Δ} {z : Space G Δ}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) (hw : Tendsto w l (𝓝 z))
    (h : ∀ᶠ i in l, ∀ t : ℝ, Admissible f R (u i + (2*t) • v i + t^2 • w i)) :
    ∀ t : ℝ, Admissible f R (x + (2*t) • y + t^2 • z) :=
  fun t => Admissible.closed ((hu.add (hv.const_smul (2*t))).add (hw.const_smul (t^2)))
    (h.mono fun _ hi => hi t)

end Perturb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
