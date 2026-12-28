module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split

/-!
# Vanishing exterior charge

The two orientations of a matrix pair are the same observable.
Consequently the family estimate for symmetric polarizations also
bounds the flux of the full derivative of the annulus cutoff.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {r : ℝ} {k : ℕ}

open Visitor (unitShell compact_unitShell)
open Visitor.Global (window)
open Shell.Visitor (Schedule)
open Splitting (symmetricPart symmetricPart_symm)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {Y : ι → PointSource n} {R : ℕ → ℕ+} {Δ B C : ℝ}

theorem label_flip (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (l : Fin m → ι) {w : Config 2 (m+1)} (hw : Function.Injective w) (a b : Fin 3) :
    H (m+1) (Fin.cons (τ (a,b)) l) w = H (m+1) (Fin.cons (τ (b,a)) l) w := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have ht (t : Fin 3 × Fin 3) := hH.tendsto (Fin.cons (τ t) l)
    (x := fun j => Stencil.site (mesh (n j)) ∘ w) hw
    (Stencil.tendsto_config ha (tendsto_const_nhds (x := w)))
  refine tendsto_nhds_unique_of_eventuallyEq (ht (a,b)) (ht (b,a))
    (Eventually.of_forall fun j => ?_)
  have he : (fun i : Fin (m+1) => (Y ((Fin.cons (τ (a,b)) l : Fin (m+1) → ι) i)).X j) =
      fun i : Fin (m+1) => (Y ((Fin.cons (τ (b,a)) l : Fin (m+1) → ι) i)).X j := by
    funext i
    cases i using Fin.cases with
    | zero =>
      have hp : Insertion.pair (a,b) = Insertion.pair (b,a) := by
        simp [Insertion.pair,add_comm]
      rw [Fin.cons_zero,Fin.cons_zero,hτ,hτ,hp]
    | succ i => simp only [Fin.cons_succ]
  simp only [PointSource.reading,he]

theorem T_symmetric (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (l : Fin m → ι) {x : Point 2} (hi : Function.Injective (Fin.cons x y)) (A : Tensor) :
    T H τ l y (symmetricPart A) x = T H τ l y A x := by
  have ht : T H τ l y A.transpose x = T H τ l y A x := by
    unfold T
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.transpose_apply,label_flip hn hs hH hτ l hi b a]
  calc
    _ = 1 / 2 * (T H τ l y A x + T H τ l y A.transpose x) := by
      simp only [T,← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [symmetricPart,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
      ring
    _ = _ := by rw [ht]; ring

theorem weight_bound (hV : Continuous V) :
    ∃ D : ℝ, ∀ u ∈ unitShell, ∀ i j, |symmetricPart (weight V Visitor.cutoff u) i j| ≤ D := by
  have hw (i j : Fin 3) : Continuous (fun u => weight V Visitor.cutoff u i j) :=
    ((Visitor.cutoff_smooth.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := axis i))).mul ((continuous_apply j).comp hV)
  have hc (t : Fin 3 × Fin 3) :
      Continuous (fun u => symmetricPart (weight V Visitor.cutoff u) t.1 t.2) :=
    (continuous_const (y := (1/2:ℝ))).mul ((hw t.1 t.2).add (hw t.2 t.1))
  choose D hD using fun t => compact_unitShell.exists_bound_of_continuousOn (hc t).continuousOn
  obtain ⟨E,hE⟩ := Finite.exists_le D
  refine ⟨E,fun u hu i j => ?_⟩
  simpa only [Real.norm_eq_abs] using (hD (i,j) u hu).trans (hE (i,j))

/-- The radial power need only be of order at most four. -/
theorem charge_integral_zero (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (hd : ∀ i, ∃ p : ℝ, (Y i).Degree p) (l : Fin m → ι)
    (hy : Function.Injective y) (hV : Continuous V) (hk : k ≤ 2) :
    Tendsto (fun r : ℝ => r^(2+k) *
      ∫ u in unitShell, T H τ l y (weight V Visitor.cutoff u) (r • u)) atTop (𝓝 0) := by
  have hf : Infinity.Sampled ν hn hs (Y ∘ l) y (T H τ l y) := by
    have he := Infinity.Sampled.of_joint hn hs hH τ hτ l hy
    simp only [Fintype.sum_prod_type] at he
    exact he
  have ht' := Infinity.family hν ht hn hs (fun i => hd (l i)) hy hf hk
    (A := fun u => symmetricPart (weight V Visitor.cutoff u))
    (fun _ _ => symmetricPart_symm _) (weight_bound hV)
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_all.mpr (fun i => eventually_gt_atTop (radius (y i)))] with r hr hlarge
  refine congrArg (fun w => r^(2+k) * w) (setIntegral_congr_fun
    Visitor.compact_unitShell.measurableSet fun u hu => ?_)
  have hx (i) : r • u ≠ y i := by
    intro he
    have ha : r ≤ radius (r • u) := by
      rw [Geometry.radius_smul hr.le]
      exact le_mul_of_one_le_right hr.le hu.1
    rw [he] at ha
    exact (hlarge i).not_ge ha
  exact T_symmetric hn hs hH hτ l
    (Fin.cons_injective_iff.mpr ⟨fun ⟨i,he⟩ => hx i he.symm,hy⟩) _

/-- Exterior flux vanishes for every homogeneous field of degree at most two. -/
theorem charge_vanishes (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (hd : ∀ i, ∃ p : ℝ, (Y i).Degree p) (l : Fin m → ι)
    (hy : Function.Injective y) (hV : Continuous V)
    (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t^k • V x) (hk : k ≤ 2) :
    Tendsto (fun r : ℝ => if hr : 0 < r then charge H τ l y V (window 0 hr)
      else 0) atTop (𝓝 0) := by
  apply (charge_integral_zero hν ht hn hs hH hτ hd l hy hV hk).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [dite_eq_left hr,charge_scale H τ l y hr hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
