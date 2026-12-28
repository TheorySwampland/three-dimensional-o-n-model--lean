module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Sign

import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! # Reflection positivity on the full known plane algebra -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge.Magnetic.Mirror

open scoped RealInnerProductSpace

variable {ι : Type} {ρ : ℝ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι}

open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal translate IsLocalL2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {Y : ι → PointSource n} {m k : ℕ} {d : ι → ℝ}

def Character (Y : ι → PointSource n) (σ : Fin 2 → ι) (τ : Fin 3 × Fin 3 → ι) : Prop :=
  ∀ {a : ι}, a ∈ Set.range σ ∨ a ∈ Set.range τ → ∀ j ξ,
    (Y a).X j (ξ ∘ axisReflection 0 0) = parity σ τ a * (Y a).X j ξ

theorem joined (p : Positive σ τ ρ) (w : Word ι ρ) :
    Function.Injective (Fin.append p.point w.point) :=
  Fin.append_injective_iff.mpr ⟨p.distinct, w.distinct, fun i k he =>
    ((w.below k).trans (p.above i)).ne (congrFun he.symm 0)⟩

namespace Grid

def row (Y : ι → PointSource n) (p : Positive σ τ ρ) :=
  sample Y p.label p.point

theorem row_bounded (Y : ι → PointSource n) (p : Positive σ τ ρ) (j : ℕ) :
    IsBoundedObservable (row Y p j) := sample_bounded ..

theorem row_mirror (hc : Character Y σ τ)
    (p : Positive σ τ ρ) (j : ℕ) (ξ : SpinConfiguration 2) :
    row Y p j (ξ ∘ axisReflection 0 (plane ρ (n j))) =
      p.sign * Transfer.group (fun i => (Y (p.label i)).X j)
        (axisReflection 0 (plane ρ (n j)) ∘ sites p.point (n j)) Finset.univ ξ := by
  rw [row, sample_apply, Positive.sign, Transfer.group, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← translated, hc (p.known i), Function.comp_apply]

def form (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℤ) (U V : Observable) : ℝ :=
  ∫ ξ, U ξ * V (ξ ∘ axisReflection 0 t) ∂ν.toMeasure

theorem form_limit (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hc : Character Y σ τ) (p q : Positive σ τ ρ) :
    Tendsto (fun j => form ν (plane ρ (n j)) (row Y p j) (row Y q j))
      atTop (𝓝 (gram H p q)) := by
  have hp := joint hj p.label q.label (joined p q.mirror)
    (s := fun j => sites p.point (n j))
    (t := fun j => axisReflection 0 (plane ρ (n j)) ∘ sites q.point (n j))
    (sites_limit hn p.point) (mirrored_limit hn ρ q.point)
  refine (hp.const_mul q.sign).congr fun j => ?_
  simp only [form, pairing, row_mirror hc, mul_left_comm _ q.sign, integral_const_mul]
  rfl

theorem B_limit (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (p : Positive σ τ ρ) (w : Word ι ρ) :
    Tendsto (fun j => pairing ν (row Y p j) (sample Y w.label w.point j))
      atTop (𝓝 (B H p w)) :=
  joint hj p.label w.label (joined p w)
    (s := fun j => sites p.point (n j)) (t := fun j => sites w.point (n j))
    (sites_limit hn p.point) (sites_limit hn w.point)

theorem form_comm (hν : IsFreeBoundaryState betaChi ν) (t : ℤ) (U V : Observable) :
    form ν t U V = form ν t V U := by
  let θ := (Normal.axis 0).mirror t
  let T := fun ξ : SpinConfiguration 2 => ξ ∘ θ
  have ht : MeasurePreserving T ν.toMeasure ν.toMeasure :=
    (Normal.axis 0).mirror_preserving (Threshold.reflected hν).1 _
  have hi : Function.Involutive T :=
    fun ξ => funext fun x => congrArg ξ ((Normal.axis 0).mirror_involutive _ x)
  let e : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2 :=
    ⟨Function.Involutive.toPerm T hi, ht.measurable, ht.measurable⟩
  have he := ht.integral_comp e.measurableEmbedding (fun ξ => V ξ * U (T ξ))
  rw [form, form, ← Normal.axis_mirror]
  refine Eq.trans ?_ he
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change U ξ * V (T ξ) = V (T ξ) * U (T (T ξ))
  rw [hi ξ, mul_comm]

def live (Y : ι → PointSource n) (l : Fin m → ι) (y : Config 2 m) (j : ℕ) : Set Site :=
  ⋃ i, (sites y (n j) i + ·) '' (box ((Y (l i)).r j) : Set Site)

theorem live_finite (Y : ι → PointSource n) (l : Fin m → ι) (y : Config 2 m) (j : ℕ) :
    (live Y l y j).Finite :=
  Set.finite_iUnion fun i => (box ((Y (l i)).r j)).finite_toSet.image _

theorem live_depends (Y : ι → PointSource n) (l : Fin m → ι) (y : Config 2 m) (j : ℕ) :
    DependsOn (sample Y l y j) (live Y l y j) := by
  intro ξ η he
  rw [sample_apply, sample_apply]
  exact Finset.prod_congr rfl fun i _ => (Y (l i)).support j fun u hu =>
    he _ (Set.mem_iUnion.mpr ⟨i, u, hu, rfl⟩)

theorem below (hn : Tendsto n atTop atTop) (Y : ι → PointSource n)
    (w : Word ι ρ) :
    ∀ᶠ j in atTop, Sphere.Below (plane ρ (n j)) (sample Y w.label w.point j) := by
  have hh : ∀ᶠ j in atTop, ∀ i, 2 * (sites w.point (n j) i 0 +
      ((Y (w.label i)).r j : ℤ)) ≤ plane ρ (n j) := by
    refine eventually_all.mpr fun i => ?_
    have hx := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (sites_limit hn w.point) i) 0
    have hi := ((hx.add ((Y (w.label i)).support_vanishes hn)).const_mul 2).eventually_lt
      (plane_limit hn ρ) (by linarith only [w.below i])
    filter_upwards [hi] with j hj
    let b := mesh (n j)
    change 2 * (b.val * (sites w.point (n j) i 0 : ℝ) +
      b.val * ((Y (w.label i)).r j : ℝ)) < b.val * (plane ρ (n j) : ℝ) at hj
    rw [← mul_add, mul_left_comm] at hj
    exact_mod_cast ((mul_lt_mul_iff_right₀ b.property).mp hj).le
  filter_upwards [hh] with j hj
  refine ⟨sample_bounded .., _, live_finite .., ?_, live_depends ..⟩
  intro v hv
  obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hv
  have hu' : u 0 ≤ ((Y (w.label i)).r j : ℤ) :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu 0)).2
  change 2 * (sites w.point (n j) i 0 + u 0) ≤ plane ρ (n j)
  exact le_trans (by omega) (hj i)

theorem above (hn : Tendsto n atTop atTop) (Y : ι → PointSource n)
    (p : Positive σ τ ρ) :
    ∀ᶠ j in atTop, live Y p.label p.point j ⊆ {v | plane ρ (n j) ≤ 2 * v 0} := by
  have hh : ∀ᶠ j in atTop, ∀ i, plane ρ (n j) ≤ 2 * (sites p.point (n j) i 0 -
      ((Y (p.label i)).r j : ℤ)) := by
    refine eventually_all.mpr fun i => ?_
    have hx := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (sites_limit hn p.point) i) 0
    have hi := (plane_limit hn ρ).eventually_lt
      ((hx.sub ((Y (p.label i)).support_vanishes hn)).const_mul 2) (by linarith only [p.above i])
    filter_upwards [hi] with j hj
    let b := mesh (n j)
    change b.val * (plane ρ (n j) : ℝ) < 2 * (b.val * (sites p.point (n j) i 0 : ℝ) -
      b.val * ((Y (p.label i)).r j : ℝ)) at hj
    rw [← mul_sub, mul_left_comm] at hj
    exact_mod_cast ((mul_lt_mul_iff_right₀ b.property).mp hj).le
  filter_upwards [hh] with j hj
  intro v hv
  obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hv
  have hu' : -((Y (p.label i)).r j : ℤ) ≤ u 0 :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu 0)).1
  change plane ρ (n j) ≤ 2 * (sites p.point (n j) i 0 + u 0)
  exact le_trans (hj i) (by omega)

variable {I : Type} [Fintype I]

def probe (Y : ι → PointSource n) (a : I → Positive σ τ ρ) (c : I → ℝ) (j : ℕ) :
    Observable := fun ξ => ∑ i, c i * row Y (a i) j ξ

theorem probe_bounded (Y : ι → PointSource n) (a : I → Positive σ τ ρ)
    (c : I → ℝ) (j : ℕ) : IsBoundedObservable (probe Y a c j) :=
  IsBoundedObservable.sum (fun i ξ => c i * row Y (a i) j ξ)
    (fun i => (row_bounded Y (a i) j).smul _)

theorem probe_above (hn : Tendsto n atTop atTop) (Y : ι → PointSource n)
    (a : I → Positive σ τ ρ) (c : I → ℝ) :
    ∀ᶠ j in atTop, ∃ A : Set Site, A.Finite ∧ A ⊆ {v | plane ρ (n j) ≤ 2 * v 0} ∧
      DependsOn (probe Y a c j) A := by
  filter_upwards [eventually_all.mpr (fun i => above hn Y (a i))] with j hj
  refine ⟨⋃ i, live Y (a i).label (a i).point j,
    Set.finite_iUnion (fun _ => live_finite ..), Set.iUnion_subset hj, ?_⟩
  intro _ _ he
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
    (live_depends Y (a i).label (a i).point j fun v hv =>
      he v (Set.mem_iUnion.mpr ⟨i,hv⟩))

theorem probe_nonneg (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (Y : ι → PointSource n) (a : I → Positive σ τ ρ) (c : I → ℝ) :
    ∀ᶠ j in atTop, 0 ≤ Sphere.mirrorSquare ν (plane ρ (n j)) (probe Y a c j) := by
  filter_upwards [probe_above hn Y a c] with j hj
  obtain ⟨A,hA,hp,hd⟩ := hj
  have hl : IsLocalL2 ν.toMeasure A (probe Y a c j) := by
    obtain ⟨hm,C,hC⟩ := probe_bounded Y a c j
    exact ⟨hm, MemLp.of_bound hm.aestronglyMeasurable C
      (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (hC ξ)), hd⟩
  have h := Dipole.Reflection.scalar_nonneg (Threshold.reflected hν).1
    (Normal.axis 0) (k := plane ρ (n j)) hA (.inr hp) hl
  rw [Normal.axis_mirror] at h
  exact h

theorem square (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (a : I → Positive σ τ ρ) (c : I → ℝ) (j : ℕ) :
    Sphere.mirrorSquare ν (plane ρ (n j)) (probe Y a c j) =
      ∑ i, ∑ k, c i * c k * form ν (plane ρ (n j)) (row Y (a i) j) (row Y (a k) j) := by
  let θ := axisReflection 0 (plane ρ (n j))
  let F (i k : I) : Observable :=
    fun ξ => row Y (a i) j ξ * row Y (a k) j (ξ ∘ θ)
  have hi (i k : I) : Integrable (F i k) ν.toMeasure :=
    ((row_bounded Y (a i) j).mul ((row_bounded Y (a k) j).reindex θ)).integrable ν
  have he (ξ : SpinConfiguration 2) :
      probe Y a c j ξ * probe Y a c j (ξ ∘ θ) = ∑ i, ∑ k, c i * c k * F i k ξ := by
    rw [probe, probe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold F; ring
  change (∫ ξ, probe Y a c j ξ * probe Y a c j (ξ ∘ θ) ∂ν.toMeasure) = _
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    fun k _ => (hi i k).const_mul (c i * c k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => (hi i k).const_mul (c i * c k))]
  simp only [integral_const_mul]
  rfl

theorem square_limit (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hc : Character Y σ τ) (a : I → Positive σ τ ρ) (c : I → ℝ) :
    Tendsto (fun j => Sphere.mirrorSquare ν (plane ρ (n j)) (probe Y a c j)) atTop
      (𝓝 (∑ i, ∑ k, c i * c k * gram H (a i) (a k))) := by
  simp only [square]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    (form_limit hn hj hc (a i) (a k)).const_mul _

theorem positive (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hj : PointSource.Joint ν Y H) (hc : Character Y σ τ) (ρ : ℝ) :
    Geometry H σ τ ρ where
  symm p q := tendsto_nhds_unique (form_limit hn hj hc p q)
    ((form_limit hn hj hc q p).congr fun _ => form_comm hν _ _ _)
  nonneg a c := ge_of_tendsto (square_limit hn hj hc a c) (probe_nonneg hν hn Y a c)

theorem pairing_probe (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : ι → PointSource n) (w : Word ι ρ)
    (a : I → Positive σ τ ρ) (c : I → ℝ) (j : ℕ) :
    pairing ν (sample Y w.label w.point j) (probe Y a c j) =
      ∑ i, c i * pairing ν (row Y (a i) j) (sample Y w.label w.point j) := by
  have hi (i : I) := ((row_bounded Y (a i) j).mul
    (sample_bounded Y w.label w.point j)).integrable ν
  have he (ξ : SpinConfiguration 2) : sample Y w.label w.point j ξ * probe Y a c j ξ =
      ∑ i, c i * (row Y (a i) j ξ * sample Y w.label w.point j ξ) := by
    rw [probe, mul_comm, Finset.sum_mul]
    simp only [mul_assoc]
  simp only [pairing, he]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (c i))]
  simp only [integral_const_mul]

theorem row_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ i, (Y i).Degree (d i))
    (hj : PointSource.Joint ν Y H) (hc : Character Y σ τ) (w : Word ι ρ) :
    BoundedRow (gram (σ := σ) (τ := τ) H) (fun p => B H p w) := by
  obtain ⟨C,hC,hb⟩ := bounded_square hν ht hn hd w
  refine ⟨C,?_⟩
  intro I f a c
  let D := ∑ i, c i * B H (a i) w
  let E := ∑ i, ∑ k, c i * c k * gram H (a i) (a k)
  have hh : D^2 ≤ C * E := by
    have h₁ := tendsto_finsetSum Finset.univ fun i _ =>
      (B_limit hn hj (a i) w).const_mul (c i)
    refine le_of_tendsto_of_tendsto (h₁.pow 2) ((square_limit hn hj hc a c).const_mul C) ?_
    filter_upwards [below hn Y w, probe_above hn Y a c, hb] with j hx hy hz
    have h := hx.cauchy hν (probe_bounded Y a c j) hy hz
    rw [pairing_probe] at h
    exact h
  change 2 * D - E ≤ C
  apply le_of_mul_le_mul_left _ hC
  nlinarith only [hh, sq_nonneg (D - C)]

end Grid

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
