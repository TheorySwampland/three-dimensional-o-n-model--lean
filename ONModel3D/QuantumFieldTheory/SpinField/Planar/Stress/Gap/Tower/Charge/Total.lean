module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Velocity

/-! # The total flux in a finite word of real source labels -/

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

open Tier.Ward (Velocity)
open Visitor.Global (window scaled scaled_smooth scaled_compact window_one)

variable {Y : ι → PointSource n} {f : Point 2 → ℝ} {i : Fin m}
    {B C : ℝ} {R : ℕ → ℕ+}

def Total (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι) : Prop :=
  ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m}, Function.Injective y →
    ∀ (v : Velocity) (g : Point 2 → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ i, g =ᶠ[𝓝 (y i)] fun _ => 1) → charge H τ l y v.field g = 0

theorem Empty.total (h : Empty H τ)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Shell.Visitor.Schedule Δ B z (mesh ∘ n) R C)
    (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (hd : ∀ i, ∃ p : ℝ, (Y i).Degree p) : Total H τ := by
  intro m l y hy v g hg hgc he
  have h₁ : Flat y g := fun i => ⟨1, he i⟩
  have hh : v.degree ≤ 2 := by cases v <;> simp [Velocity.degree]
  have hl := charge_vanishes hν ht hn hs hH hτ hd l hy v.smooth.continuous
    (fun r _ x => v.homogeneous r x) hh
  refine tendsto_nhds_unique (tendsto_const_nhds (x := charge H τ l y v.field g)) (hl.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_all.mpr
    (fun i => eventually_gt_atTop (radius (y i)))] with r hr hr'
  rw [dite_eq_left hr]
  refine (h.congr hH l hy v.smooth v.killing hg hgc h₁ (scaled_smooth 0 r)
    (scaled_compact 0 hr) (fun i => ?_)).symm
  have he' : ⇑(window 0 hr) =ᶠ[𝓝 (y i)] fun _ => 1 :=
    window_one hr (by rw [sub_zero]; exact hr' i)
  exact (he i).trans he'.symm

theorem Isolates.value (h : Isolates y i g) (b : Fin m) :
    g =ᶠ[𝓝 (y b)] fun _ => if b = i then 1 else 0 := by
  by_cases hb : b = i
  · subst b
    simpa only [ite_true] using h.here
  simpa only [ite_eq_right hb] using h.there b hb

theorem Total.sum (h : Total H τ) (hH : PointSource.Joint ν Y H)
    (l : Fin m → ι) (hy : Function.Injective y) (v : Velocity)
    {f : Fin m → Point 2 → ℝ} (hf : ∀ i, Isolates y i (f i)) :
    (∑ i, charge H τ l y v.field (f i)) = 0 := by
  let g := fun x => ∑ i, f i x
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun i _ => (hf i).smooth
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion
      (fun i => show IsCompact (tsupport (f i)) from (hf i).compact)) fun z hz => ?_
    by_contra hn
    exact hz (Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport
      (fun hi => hn (Set.mem_iUnion.mpr ⟨i, hi⟩)))
  have he (i : Fin m) : g =ᶠ[𝓝 (y i)] fun _ => 1 := by
    filter_upwards [eventually_all.mpr (fun j => (hf j).value i)] with z hz
    simp only [g, hz, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hi (i : Fin m) (_ : i ∈ Finset.univ) : Integrable
      (fun z => T H τ l y (weight v.field (f i) z) z) :=
    integrable hH hy v.smooth (hf i).smooth (hf i).compact (hf i).flat
  refine Eq.trans ?_ (h l hy v g hg hc he)
  unfold charge
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hd : fderiv ℝ g x = ∑ i, fderiv ℝ (f i) x :=
    fderiv_fun_sum (A := f) (fun i _ => (hf i).smooth.differentiable (by simp) x)
  simp only [T, weight, hd, sum_apply, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Total.two (h : Total H τ) (hH : PointSource.Joint ν Y H)
    (l : Fin 2 → ι) {y : Config 2 2} (hy : Function.Injective y)
    (v : Velocity) (hf : Isolates y 0 f) (hg : Isolates y 1 g) :
    charge H τ l y v.field f + charge H τ l y v.field g = 0 := by
  have he : ∀ i, Isolates y i (![f,g] i) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    using h.sum hH l hy v he

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
