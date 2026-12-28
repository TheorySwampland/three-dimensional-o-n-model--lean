module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Entry

/-!
# Exterior differentiability with the shell coordinates held fixed

A single symmetric tensor is expanded in matrix units. Their
coefficients depend only on the compact integration variables.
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

variable {k d : ℕ} {r t : ℝ} {X : Config 2 k} {w : Fin k → ℝ}

variable {T : Moving} {u : Config 2 (k+1)}

theorem Stack.eval_joint (P : Stack k r) (l : Fin m → Fin 2)
    (hf : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m),
      Function.Injective (withCenter y) → AnalyticAt ℝ (F m l) y) :
    Joint r (fun u => P.eval F u m l) := by
  intro y hy v hv
  refine ContDiffAt.sum (s := Finset.univ) (f := fun j (q : Config 2 m × Config 2 k) =>
    P.factor j q.2 * F (P.length+m) (Fin.append (P.label j) l)
      (Fin.append (P.point j q.2) q.1)) ?_
  intro j _
  exact ((P.smooth_factor j).comp contDiff_snd).contDiffAt.mul
    ((hf _ _ ((P.cluster j v hv).join hy)).contDiffAt.comp (y,v)
      (f := fun q : Config 2 m × Config 2 k => Fin.append (P.point j q.2) q.1)
      (smooth_append P j m).contDiffAt)

def Stack.multiplier (P : Stack k (r/4)) (b : Point 2) (i : P.ι × Fin 3 × Fin 3)
    (u : Config 2 (k+1)) : ℝ :=
  P.factor i.1 (Fin.tail u) * (r^4 * (strain (field b) (u 0) i.2.1 i.2.2 / 2))

theorem Stack.multiplier_smooth (P : Stack k (r/4)) (b : Point 2)
    (i : P.ι × Fin 3 × Fin 3) : ContDiff ℝ ∞ (P.multiplier b i) :=
  ((P.smooth_factor i.1).comp (smooth_tail k)).mul (contDiff_const.mul
    ((((strain_isWindow (field_compact b)).2.2 i.2.1 i.2.2).comp
      (contDiff_apply ℝ _ 0)).div_const _))

def Stack.basis (P : Stack k (r/4)) (T : Moving)
    (i : P.ι × Fin 3 × Fin 3) (u : Config 2 (k+1)) : Reading :=
  fun m l y => T (P.length+m) (pair i.2) (Fin.append (P.label i.1) l) (r • u 0)
    (Fin.append (P.point i.1 (Fin.tail u)) y)

def Stack.anchored (P : Stack k (r/4)) (T : Moving) (b : Point 2)
    (u : Config 2 (k+1)) : Reading :=
  fun m l y => ∑ i, P.multiplier b i u * P.basis T i u m l y

theorem Stack.anchored_eq (P : Stack k (r/4)) (T : Moving) (b : Point 2)
    (u : Config 2 (k+1)) (l : Fin m → Fin 2) (y : Config 2 m)
    (he : ∀ j, T (P.length+m) (strain (field b) (u 0)) (Fin.append (P.label j) l)
        (r • u 0) (Fin.append (P.point j (Fin.tail u)) y) =
        ∑ i : Fin 3 × Fin 3, strain (field b) (u 0) i.1 i.2 / 2 *
          T (P.length+m) (pair i) (Fin.append (P.label j) l)
            (r • u 0) (Fin.append (P.point j (Fin.tail u)) y)) :
    P.anchored T b u m l y = P.insert T b u m l y := by
  rw [Stack.anchored,Stack.insert,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he j, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [multiplier,basis]; ring

theorem Stack.regular_eq (P : Stack k (r/4)) (hT : Regular T) (b : Point 2)
    (hr : 0 < r) (hu : u ∈ shell (k+1)) (l : Fin m → Fin 2) (hy : Beyond r y) :
    P.anchored T b u m l y = P.insert T b u m l y :=
  P.anchored_eq T b u l y fun j =>
    hT.entries _ (strain_symm _ _) (P.apart hr hy j hu)

theorem Stack.basis_joint (P : Stack k (r/4)) (hT : Regular T)
    (hr : 0 < r) (i : P.ι × Fin 3 × Fin 3) (l : Fin m → Fin 2) :
    Joint r (fun u => P.basis T i u m l) := by
  intro y hy u hu
  have ha := hT.analytic (Fin.append (P.label i.1) l) _ (pair_symm i.2)
    _ _ (P.apart hr hy i.1 hu)
  let v (p : Config 2 m × Config 2 (k+1)) : Point 2 := r • p.2 0
  let w (p : Config 2 m × Config 2 (k+1)) : Config 2 (P.length+m) :=
    Fin.append (P.point i.1 (Fin.tail p.2)) p.1
  have hv : ContDiff ℝ ∞ v := by unfold v; fun_prop
  have hw : ContDiff ℝ ∞ w := (smooth_append P i.1 m).comp
    (contDiff_fst.prodMk ((smooth_tail k).comp contDiff_snd))
  exact ha.contDiffAt.comp (y,u) (f := fun p => (v p,w p)) (hv.prodMk hw).contDiffAt

theorem Stack.anchored_joint (P : Stack k (r/4)) (hT : Regular T) (b : Point 2)
    (hr : 0 < r) (l : Fin m → Fin 2) :
    Joint r (fun u => P.anchored T b u m l) := by
  intro y hy u hu
  refine ContDiffAt.sum (s := Finset.univ) (f := fun i (p : Config 2 m × Config 2 (k+1)) =>
    P.multiplier b i p.2 * P.basis T i p.2 m l p.1) ?_
  intro i _
  exact ((P.multiplier_smooth b i).comp contDiff_snd).contDiffAt.mul
    (P.basis_joint hT hr i l y hy u hu)

open Compact.Active (append_analytic finite_analytic)

theorem positive_entries (G : ScalarStressKernel 2 (Fin 2)) (c : Part)
    (Δ B t : ℝ) (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m)
    {A : Tensor} (hA : A.IsSymm) :
    positive G c Δ B t m A l x y = ∑ j : Fin 3 × Fin 3,
      A j.1 j.2 / 2 * positive G c Δ B t m (pair j) l x y := by
  let f := fun D : Tensor => positive G c Δ B t m D l x y
  have hf : IsLinearMap ℝ f := by
    constructor
    · intro D E
      simp only [f,positive,Compact.split_one,Insertion.Radial.coefficient,weight_add,
        mul_add,add_mul,Finset.sum_add_distrib]
    · intro a D
      simp only [f,positive,Compact.split_one,Insertion.Radial.coefficient,weight_smul,
        smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  let L := IsLinearMap.mk' f hf
  change L A = ∑ j : Fin 3 × Fin 3, (A j.1 j.2 / 2) • L (pair j)
  simp only [← map_smul,← map_sum,Insertion.sum_pair A hA]

theorem positive_analytic (hG : V.Profile ν z G) (Δ B : ℝ) (l : Fin m → Fin 2)
    (A : Tensor) (hc : Compact.Clear ![x] ![t] y) :
    AnalyticAt ℝ (positive G c Δ B t m A l x) y := by
  have hf := finite_analytic hG Δ B A l (v := Fin.cons x y) (t := t)
    (by simpa only [Fin.cons_zero, Fin.tail_cons] using hc)
  simpa only [Function.comp_def,Compact.Active.finite,Fin.cons_zero,Fin.tail_cons,positive]
    using hf.comp (Compact.prepend_analytic x y)

theorem Stack.positive_eq (P : Stack k (r/4)) (G : ScalarStressKernel 2 (Fin 2))
    (c : Part) (Δ B t : ℝ) (b : Point 2) (u : Config 2 (k+1)) (l : Fin m → Fin 2)
    (y : Config 2 m) :
    P.anchored (positive G c Δ B t) b u m l y =
      P.insert (positive G c Δ B t) b u m l y :=
  P.anchored_eq _ b u l y fun _ => positive_entries _ _ _ _ _ _ _ _ (strain_symm _ _)

theorem Stack.positive_basis (P : Stack k (r/4)) (hG : V.Profile ν z G) (Δ B : ℝ)
    (ht : t ∈ Set.Ioo 0 (r/100)) (hu : u ∈ shell (k+1))
    (l : Fin m → Fin 2) (hy : Beyond r y) (j : P.ι × Fin 3 × Fin 3) :
    AnalyticAt ℝ (P.basis (positive G c Δ B t) j u m l) y :=
  (positive_analytic hG Δ B (Fin.append (P.label j.1) l) (pair j.2)
    (P.clear ht hy j.1 hu)).comp (f := fun z => Fin.append (P.point j.1 (Fin.tail u)) z)
      (append_analytic _ y)

theorem Stack.regular_basis (P : Stack k (r/4)) {T : Moving} (hT : Regular T)
    (hr : 0 < r) (hu : u ∈ shell (k+1))
    (l : Fin m → Fin 2) (hy : Beyond r y) (j : P.ι × Fin 3 × Fin 3) :
    AnalyticAt ℝ (P.basis T j u m l) y :=
  (hT.analytic (Fin.append (P.label j.1) l) (pair j.2) (pair_symm _)
    _ _ (P.apart hr hy j.1 hu)).comp
      (f := fun z => (r • u 0, Fin.append (P.point j.1 (Fin.tail u)) z))
      (analyticAt_const.prod (append_analytic _ y))

theorem Stack.basis_limit (P : Stack k (r/4))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (B : ℝ) (hr : 0 < r) (i : P.ι × Fin 3 × Fin 3)
    (l : Fin m → Fin 2) (hy : Beyond r y) (ds : List (Point 2)) :
    TendstoUniformlyOn (fun t u => actions Δ ds (P.basis (positive G c Δ B t) i u m l) y)
      (fun u => actions Δ ds (P.basis (mixed G c Δ B) i u m l) y) (𝓝[>] 0) (shell (k+1)) := by
  let Q (u : Config 2 (k+1)) := (r • u 0,P.point i.1 (Fin.tail u),y)
  have hQ : Continuous Q :=
    ((continuous_apply 0).const_smul r).prodMk
      (((P.smooth i.1).continuous.comp (smooth_tail k).continuous).prodMk continuous_const)
  have hi : ∀ q ∈ Q '' shell (k+1),
      Function.Injective (withCenter (Fin.cons q.1 (Fin.append q.2.1 q.2.2))) := by
    rintro _ ⟨u,hu,rfl⟩
    exact P.apart hr hy _ hu
  have hc := Compact.active_actions hν hS h ht hn hd hG (pair_symm i.2)
    B (Fin.append (P.label i.1) l) ds ((compact_shell (k+1)).image hQ) hi
  exact (hc.comp Q).mono (Set.subset_preimage_image _ _)

theorem Stack.anchored_limit (P : Stack k (r/4))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hG : V.Profile ν z G)
    (B : ℝ) (hr : 0 < r) (b : Point 2)
    (l : Fin m → Fin 2) (hy : Beyond r y) (ds : List (Point 2)) :
    TendstoUniformlyOn (fun t u => actions Δ ds
        (P.anchored (positive G c Δ B t) b u m l) y)
      (fun u => actions Δ ds (P.anchored (mixed G c Δ B) b u m l) y)
      (𝓝[>] 0) (shell (k+1)) := by
  have hT := Compact.active_regular hν hS h ht hn hd hG B
  have he := shell_sum (fun i => (P.multiplier_smooth b i).continuous)
    (fun i => P.basis_limit hν hS h ht hn hd hG B hr i l hy ds)
  refine (he.congr ?_).congr_right ?_
  · filter_upwards [Ioo_mem_nhdsGT (show 0 < r/100 by positivity)] with t h₀ u hu
    exact (actions_sum (P.positive_basis hG Δ B h₀ hu l hy)
      (fun i => P.multiplier b i u) Δ ds).symm
  · intro u hu
    exact (actions_sum (P.regular_basis hT hr hu l hy)
      (fun i => P.multiplier b i u) Δ ds).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
