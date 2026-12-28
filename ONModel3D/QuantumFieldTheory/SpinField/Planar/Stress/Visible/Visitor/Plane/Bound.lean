module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Plane.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Regular

/-!
# Uniform error on one stress insertion

Each coefficient of the stress is controlled by a reflected pair
of finite-width words. The width is sent to zero at a fixed point
after using the common norm bound over the entire compact set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

def GramBound (K : Kernel 2) (Δ B ρ : ℝ) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m},
    Function.Injective y → (∀ i, ρ/2 < y i 0) →
    ∀ {L : Set (Point 2)}, IsCompact L → (∀ x ∈ L, OpenSlot ρ y x) →
    ∀ {A : Tensor}, A.IsSymm → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ x ∈ L, |∑ i : Index, ∑ j : Index,
        Insertion.Radial.coefficient Δ B (Real.sqrt 2*t) A i *
        Insertion.Radial.coefficient Δ B (Real.sqrt 2*t) A j *
        K ((m+2)+(m+2)) (Fin.append (labels l i) (labels l j))
          (Fin.append (planeMirror ρ ∘ points t (x,y) i) (points t (x,y) j))| ≤ C

theorem Test.tendsto (q : Test ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0) (hx : OpenSlot ρ y x) (A : Tensor) :
    Tendsto (fun t => ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2*t) A i *
      q.value K (m+2) (labels l i) (points t (x,y) i))
      (𝓝[>] 0) (𝓝 (q.tensor K Δ B m A l x y)) := by
  refine (tendsto_finsetSum Finset.univ (fun j _ => (magnetic_prefix hν hS h (q.b j).label l
    (planeMirror ρ ∘ (q.b j).point) A B (hx.join hy ha (q.b j))).const_mul (q.w j))).congr ?_
  intro t
  simp only [Test.value,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem GramBound.fixed (hg : GramBound K Δ B ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G) (hρ : 0 < ρ)
    (l : Fin m → Fin 2) (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    {L : Set (Point 2)} (hL : IsCompact L) (hi : ∀ x ∈ L, OpenSlot ρ y x)
    {A : Tensor} (hA : A.IsSymm) :
    ∃ D : ℝ, 0 < D ∧ ∀ q : Test ρ, ∀ ε : ℝ, 0 < ε → q.Close K (reading G c) ε →
      ∀ x ∈ L, |mixed G c Δ B m A l x y - q.tensor K Δ B m A l x y| ≤ ε * D := by
  obtain ⟨C,hC,hb⟩ := hg l hy ha hL hi hA
  refine ⟨Real.sqrt C,by positivity,?_⟩
  intro q ε hε hq x hx
  have hs := hi x hx
  have h₁ : Tendsto (fun t => ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2*t) A i *
      reading G c (m+2) (labels l i) (points t (x,y) i))
      (𝓝[>] 0) (𝓝 (mixed G c Δ B m A l x y)) := by
    exact Compact.active_limit hν hS h ht hn hd hG hA B l (hs.apart hρ hy ha)
  apply le_of_tendsto (h₁.sub (q.tendsto hν hS h B l hy ha hs A)).abs
  filter_upwards [hb,points_eventually (hs.distinct hy),points_above hs.1 ha] with t ht' hp ha'
  let d (i : Index) : PlaneWord ρ := ⟨m+2,labels l i,points t (x,y) i,hp i,ha' i⟩
  let w := Insertion.Radial.coefficient Δ B (Real.sqrt 2*t) A
  have h₀ : planeNorm K ρ d w ≤ Real.sqrt C :=
    Real.sqrt_le_sqrt ((le_abs_self _).trans (ht' x hx))
  have hbound := (hq d w).trans (mul_le_mul_of_nonneg_left h₀ hε.le)
  simp only [mul_sub, Finset.sum_sub_distrib] at hbound
  exact hbound

theorem Test.entries (q : Test ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0) (hx : OpenSlot ρ y x)
    {A : Tensor} (hA : A.IsSymm) :
    q.tensor K Δ B m A l x y = ∑ k : Fin 3 × Fin 3, A k.1 k.2 / 2 *
      q.tensor K Δ B m (pair k) l x y := by
  simp only [Test.tensor,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (congrArg (q.w j * ·) (pure_entries hν hS h hA
    (Fin.append (q.b j).label l) (hx.join hy ha (q.b j)) B)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm (q.w j) (A k.1 k.2 / 2) _

theorem GramBound.varying (hg : GramBound K Δ B ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G) (hρ : 0 < ρ)
    (l : Fin m → Fin 2) (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    {L : Set (Point 2)} (hL : IsCompact L) (hi : ∀ x ∈ L, OpenSlot ρ y x)
    {A : Point 2 → Tensor} (hc : Continuous A) (hA : ∀ x, (A x).IsSymm) :
    ∃ D : ℝ, ∀ q : Test ρ, ∀ ε : ℝ, 0 < ε → q.Close K (reading G c) ε →
      ∀ x ∈ L, |mixed G c Δ B m (A x) l x y - q.tensor K Δ B m (A x) l x y| ≤ ε * D := by
  choose C hC hb using fun k =>
    hg.fixed hν hS h ht hn hd hG hρ l hy ha hL hi (pair_symm k)
  have he (k : Fin 3 × Fin 3) : Continuous (fun x => A x k.1 k.2 / 2) :=
    ((show Continuous (fun D : Tensor => D k.1 k.2) from
      (continuous_apply k.2).comp (continuous_apply k.1)).comp hc).div_const _
  choose D hD using fun k => hL.exists_bound_of_continuousOn (he k).continuousOn
  refine ⟨∑ k, D k * C k,?_⟩
  intro q ε hε hq x hx
  have hT := Compact.active_regular hν hS h ht hn hd hG B
  rw [hT.entries l (hA x) ((hi x hx).apart hρ hy ha),
    q.entries hν hS h B l hy ha (hi x hx) (hA x),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub,abs_mul, mul_left_comm ε]
  exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hD k x hx)
    (hb k q ε hε hq x hx) (abs_nonneg _) ((norm_nonneg _).trans (hD k x hx))

theorem Approximation.flux {q : ℝ → Test ρ} (hq : Approximation K (reading G c) q)
    (hb : GramBound K Δ B ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G) (hρ : 0 < ρ)
    (l : Fin m → Fin 2) (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    {g : RealTest} (hg : IsCompact (rim g)) (hi : ∀ x ∈ rim g, OpenSlot ρ y x) (a : Fin 3) :
    Tendsto (fun ε => localFlux ((q ε).tensor K Δ B) l y g a) (𝓝[>] 0)
      (𝓝 (localFlux (mixed G c Δ B) l y g a)) := by
  obtain ⟨C,hC⟩ := hb.varying hν hS h ht hn hd hG hρ l hy ha hg hi
    (traction_continuous g a) (traction_symm g a)
  have hT := Compact.active_regular hν hS h ht hn hd hG B
  have hf := (hT.continuousOn l (traction_continuous g a).continuousOn
    (fun x _ => traction_symm g a x) (fun x hx => (hi x hx).apart hρ hy ha)).integrableOn_compact (μ := volume) hg
  have ht' : Tendsto (fun ε => ε * C * volume.real (rim g)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C).mul_const (volume.real (rim g))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hq' := ((q ε).continuous hν hS h B l hy ha (traction_continuous g a)
    (traction_symm g a) hi).integrableOn_compact (μ := volume) hg
  rw [norm_sub_rev, hT.integral, (q ε).integral, ← integral_sub hf hq']
  refine norm_setIntegral_le_of_norm_le_const hg.measure_lt_top fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact hC (q ε) ε hε (hq ε hε) x hx

theorem Approximation.law {q : ℝ → Test ρ} (hq : Approximation K (reading G c) q)
    (hb : GramBound K Δ B ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G) (hρ : 0 < ρ)
    (he : EmptyLaw (Visitor.pure K Δ B)) (hl : LegLaw Δ K (Visitor.pure K Δ B)) :
    Law (above ρ) Δ (reading G c) (mixed G c Δ B) := by
  constructor
  · intro m l y hy ha a g p r hr hp hg hs
    have hi := open_rim hp hg (rim_outside hg hs)
    refine tendsto_nhds_unique (hq.flux hb hν hS h ht hn hd hG hρ l hy ha hg.compact_rim hi a)
      (tendsto_const_nhds.congr fun ε => ?_)
    exact ((q ε).law hν hS h he hl |>.empty l y hy ha a g p r hr hp hg hs).symm
  · intro m l y hy ha i a g p r hr hp hg h₁ hs
    have hi := open_rim hp hg (rim_leg hg h₁ hs)
    have hz : Function.Injective (withCenter y) :=
      (plane_exterior hρ ⟨m,l,y,hy,ha⟩).1
    have hF : DifferentiableAt ℝ (reading G c m l) y :=
      (hG.analytic_target l hz).differentiableAt
    refine tendsto_nhds_unique (hq.flux hb hν hS h ht hn hd hG hρ l hy ha hg.compact_rim hi a)
      ((hq.leg h.analytic hρ l hy ha hF Δ i a).congr fun ε => ?_)
    exact ((q ε).law hν hS h he hl |>.leg l y hy ha i a g p r hr hp hg h₁ hs).symm

theorem local_of_gram (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (hb : ∀ ρ, 0 < ρ → GramBound K Δ B ρ)
    (he : EmptyLaw (Visitor.pure K Δ B)) (hl : LegLaw Δ K (Visitor.pure K Δ B)) :
    Law punctured Δ (reading G c) (mixed G c Δ B) := by
  obtain ⟨ρ,hρ,q,hq⟩ := source_tests hν hS h ht hn hd hG
  exact (hq.law (hb ρ hρ) hν hS h ht hn hd hG hρ he hl).punctured
    (Compact.active_regular hν hS h ht hn hd hG B)
    (fun _ _ hy => hG.analytic_target _ hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
