module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition

/-! # Integrability and independence of the local cutoff -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Charge

open WardFlux (jac)
open WardFlux.Single (Killing localAction)

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι} {σ : Fin 2 → ι}
    {H : PointSource.Collection ι} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

variable {Y : ι → PointSource n} {f : Point 2 → ℝ} {x : Point 2}

def Flat (y : Config 2 m) (g : Point 2 → ℝ) : Prop :=
  ∀ i, ∃ c : ℝ, g =ᶠ[𝓝 (y i)] fun _ => c

theorem weight_zero (V : Point 2 → Point 2) {c : ℝ}
    (h : g =ᶠ[𝓝 x] fun _ => c) : weight V g x = 0 := by
  ext a b
  rw [weight, h.fderiv_eq]
  simp

theorem T_zero (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (x : Point 2) :
    T H τ l y 0 x = 0 := by simp [T]

theorem continuous (hH : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (hflat : Flat y g) :
    Continuous (fun x => T H τ l y (weight V g x) x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ Set.range y
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hflat i
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hc.eventuallyEq_nhds] with w hw
    rw [weight_zero V hw, T_zero]
  have hi : Function.Injective (Fin.cons x y) := Fin.cons_injective_iff.mpr ⟨hx, hy⟩
  have hs : Continuous (fun w => (Fin.cons w y : Config 2 (m+1))) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases
    · exact continuous_id
    · exact continuous_const
  unfold T weight
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  exact (((hg'.clm_apply continuous_const).mul ((continuous_apply b).comp hV.continuous)).div_const
    2).continuousAt.mul ((hH.analytic (Fin.cons (τ (a,b)) l) hi).continuousAt.comp
      (f := fun w => (Fin.cons w y : Config 2 (m+1))) hs.continuousAt)

theorem integrable (hH : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hflat : Flat y g) : Integrable (fun x => T H τ l y (weight V g x) x) := by
  refine (continuous hH hy hV hg hflat).integrable_of_hasCompactSupport (hc.mono' ?_)
  intro x hx
  by_contra h
  apply hx
  have he : g =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  change T H τ l y (weight V g x) x = 0
  rw [weight_zero V he, T_zero]

theorem charge_sub (hH : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (h₁ : Flat y f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (h₂ : Flat y g) :
    charge H τ l y V (f-g) = charge H τ l y V f - charge H τ l y V g := by
  unfold charge
  rw [← integral_sub (integrable (τ := τ) (l := l) hH hy hV hf hfc h₁) (integrable (τ := τ) (l := l) hH hy hV hg hgc h₂)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [T, weight, fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    sub_apply, sub_mul, sub_div, Finset.sum_sub_distrib]

theorem charge_add (hH : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (h₁ : Flat y f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (h₂ : Flat y g) :
    charge H τ l y V (f+g) = charge H τ l y V f + charge H τ l y V g := by
  unfold charge
  rw [← integral_add (integrable (τ := τ) (l := l) hH hy hV hf hfc h₁) (integrable (τ := τ) (l := l) hH hy hV hg hgc h₂)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [T, weight, fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply, add_mul, add_div, Finset.sum_add_distrib]

theorem Empty.congr (h : Empty H τ) (hH : PointSource.Joint ν Y H)
    (l : Fin m → ι) (hy : Function.Injective y) (hV : ContDiff ℝ ∞ V) (hk : Killing V)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (h₁ : Flat y f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (he : ∀ i, f =ᶠ[𝓝 (y i)] g) :
    charge H τ l y V f = charge H τ l y V g := by
  have h₂ : Flat y g := by
    intro i
    obtain ⟨c, hc⟩ := h₁ i
    exact ⟨c, (he i).symm.trans hc⟩
  rw [← sub_eq_zero, ← charge_sub hH hy hV hf hfc h₁ hg hgc h₂]
  refine h l hy hV hk (hf.sub hg) (hfc.sub hgc) fun i => ?_
  filter_upwards [he i] with x hx
  rw [Pi.sub_apply, hx, sub_self]

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
