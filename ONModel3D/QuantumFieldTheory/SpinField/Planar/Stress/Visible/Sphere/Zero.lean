module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Wall

/-! At order zero the plane estimate follows directly from the local degree
and the magnetic limits. It involves neither a Ward identity nor an
identified continuum stress. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {c : Part} {n : ℕ → ℕ} {Z : Gap.Local c n} {m : ℕ}
    {ι : Type} [Fintype ι] {X : Observable} {t : ℤ}

theorem PlaneWord.distinct_center (a : PlaneWord ρ) (hρ : 0 < ρ) :
    Function.Injective (Gap.withCenter a.point) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, a.distinct⟩
  rintro ⟨i, he⟩
  have ht := a.above i
  rw [he, Pi.zero_apply] at ht
  exact (half_pos hρ).not_gt ht

theorem sample_limit (hn : Tendsto n atTop atTop) (hρ : 0 < ρ)
    (hp : Z.Presents ν z G 1)
    (hG : ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Function.Injective (Gap.withCenter y) →
      ContinuousAt (Gap.target G c l) y) (a : PlaneWord ρ) :
    Tendsto (fun j => Gap.pairing ν (Z.X j) (sample z (n j) a)) atTop
      (𝓝 (Gap.target G c a.label a.point)) := by
  have hi := a.distinct_center hρ
  have he := hp.tendsto a.label (fun j => sites (n j) a) hi
    ((sites_limit a).comp hn) (hG a.label hi)
  rw [one_mul] at he
  exact he

theorem plane_zero (hν : IsFreeBoundaryState betaChi ν)
    (hm : ∀ m, HasSpinKernelLimit ν z K m) (hw : WallComparison ν)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hp : Z.Presents ν z G 1)
    (hG : ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Function.Injective (Gap.withCenter y) →
      ContinuousAt (Gap.target G c l) y) :
    PlaneBound K p 0 (fun _ l => Gap.target G c l) := by
  obtain ⟨A, hA, ha⟩ := degree_square hν hw hn hd
  refine ⟨A, 1, hA, one_pos, ?_⟩
  intro ρ hρ hρ' ι _ a w
  have hl (u : PlaneWord ρ) := sample_limit hn hρ hp hG u
  have hs := ha ρ hρ hρ'
  have hh := plane_cauchy_of_limit hν hm hn hρ (hs.mono fun _ h => h.1)
    (hs.mono fun _ h => h.2) hl a w
  have hv := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ A * ρ ^ (-p))] at hv
  rw [Nat.cast_zero, zero_sub]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
