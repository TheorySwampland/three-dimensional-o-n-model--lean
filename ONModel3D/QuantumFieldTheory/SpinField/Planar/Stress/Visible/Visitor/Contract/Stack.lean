module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Contract.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-!
# A finite family of magnetic prefixes

The prefix points and their scalar coefficients vary smoothly on the
product of shells. At every step all new points remain strictly inside
the radius reserved for exterior spectators.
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

structure Stack (k : ℕ) (r : ℝ) where
  ι : Type
  [finite : Fintype ι]
  length : ℕ
  label : ι → Fin length → Fin 2
  point : ι → Config 2 k → Config 2 length
  factor : ι → Config 2 k → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (point i)
  smooth_factor : ∀ i, ContDiff ℝ ∞ (factor i)
  cluster : ∀ i, ∀ u ∈ shell k, Cluster r (point i u)

attribute [instance] Stack.finite

def Stack.eval (P : Stack k r) (F : Reading) (u : Config 2 k) : Reading :=
  fun m l y => ∑ i, P.factor i u * F (P.length + m)
    (Fin.append (P.label i) l) (Fin.append (P.point i u) y)

theorem empty_center (y : Config 2 0) : Function.Injective (withCenter y) :=
  centered_iff.mpr ⟨fun i => i.elim0,fun i => i.elim0⟩

def empty (r : ℝ) : Stack 0 r where
  ι := Unit
  length := 0
  label := 0
  point := 0
  factor := 1
  smooth _ := contDiff_const
  smooth_factor _ := contDiff_const
  cluster _ _ _ := ⟨empty_center _,fun i => i.elim0⟩

def outerWeight (Δ B r t : ℝ) (b : Point 2) (i : Index) (x : Point 2) : ℝ :=
  r^4 * Insertion.Radial.coefficient Δ B (Real.sqrt 2*t) (strain (field b) x) i

theorem outerWeight_smooth (Δ B r t : ℝ) (b : Point 2) (i : Index) :
    ContDiff ℝ ∞ (outerWeight Δ B r t b i) := by
  have hs := (strain_isWindow (field_compact b)).2.2
  unfold outerWeight Insertion.Radial.coefficient weight Matrix.trace
  simp only [Matrix.diag_apply]
  exact contDiff_const.mul (contDiff_const.mul
    ((((ContDiff.sum (s := Finset.univ) fun j _ => hs j j).div_const _).sub (hs _ _)).add
      (contDiff_const.mul (hs _ _))))

def grow {α : Type} (q : Fin d → α) (a b : α) : Fin (d+2) → α :=
  Fin.snoc (Fin.snoc q a) b

def extendPoints (u : Config 2 d) (x : Point 2) (t : ℝ) (i : Index) : Config 2 (d+2) :=
  grow u (x + (Real.sqrt 2*t) • dir i) (x - (Real.sqrt 2*t) • dir i)

theorem extend_cluster {u : Config 2 d} (hu : Cluster (r/4) u)
    (ht : t ∈ Set.Ioo 0 (r/100)) (hx : radius x ∈ Set.Icc r (2*r)) (i : Index) :
    Cluster r (extendPoints u x t i) := by
  have h₀ : Beyond r (0 : Config 2 0) := ⟨empty_center _,fun j => j.elim0⟩
  obtain ⟨hy,ha,hb⟩ := split_window ht hx h₀ i
  have hj := centered_snoc (centered_snoc (hu.join hy))
  rw [Fin.append_right_nil _ _ rfl] at hj
  refine ⟨hj,?_⟩
  intro j
  unfold extendPoints grow
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact hb
  | cast j =>
    rw [Fin.snoc_castSucc]
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact ha
    | cast j =>
      rw [Fin.snoc_castSucc]
      linarith [hu.2 j, ht.1, ht.2]

theorem smooth_tail (k : ℕ) : ContDiff ℝ ∞ (fun z : Config 2 (k+1) =>
    (Fin.tail z : Config 2 k)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ _ i.succ

theorem smooth_grow {a b : Config 2 k → Point 2} {X : Config 2 k → Config 2 d}
    (hX : ContDiff ℝ ∞ X) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun u => grow (X u) (a u) (b u)) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold grow
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hb
  | cast i =>
    simp only [Fin.snoc_castSucc]
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using ha
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (contDiff_apply ℝ _ i).comp hX

def Stack.extend (P : Stack k (r/4)) (Δ B : ℝ) (b : Point 2)
    (ht : t ∈ Set.Ioo 0 (r/100)) : Stack (k+1) r where
  ι := Index × P.ι
  length := P.length+2
  label s := grow (P.label s.2) (color s.1) (color s.1)
  point s u := extendPoints (P.point s.2 (Fin.tail u)) (r • u 0) t s.1
  factor s u := outerWeight Δ B r t b s.1 (u 0) * P.factor s.2 (Fin.tail u)
  smooth s := by
    have hx : ContDiff ℝ ∞ (fun u : Config 2 (k+1) => r • u 0) := by fun_prop
    exact smooth_grow ((P.smooth s.2).comp (smooth_tail k))
      (hx.add contDiff_const) (hx.sub contDiff_const)
  smooth_factor s :=
    ((outerWeight_smooth Δ B r t b s.1).comp (contDiff_apply ℝ _ 0)).mul
      ((P.smooth_factor s.2).comp (smooth_tail k))
  cluster s u hu :=
    extend_cluster (P.cluster s.2 (Fin.tail u) (fun j => hu j.succ)) ht
      (unit_moving (by linarith [ht.1,ht.2]) (hu 0)) s.1

theorem Stack.eval_extend (hn : Tendsto n atTop atTop) (hG : V.Profile ν z G)
    (P : Stack k (r/4)) (Δ B : ℝ) (b : Point 2) (ht : t ∈ Set.Ioo 0 (r/100))
    {u : Config 2 (k+1)} (hu : u ∈ shell (k+1))
    (l : Fin m → Fin 2) (hy : Beyond r y) :
    (P.extend Δ B b ht).eval (fun _ l => target G c l) u m l y =
      ∑ i : Index, outerWeight Δ B r t b i (u 0) *
        P.eval (fun _ l => target G c l) (Fin.tail u) (m+2)
          (labels l i) (points t (r • u 0,y) i) := by
  let f (s : Index × P.ι) : ℝ :=
    outerWeight Δ B r t b s.1 (u 0) * P.factor s.2 (Fin.tail u) *
      target G c (Fin.append (grow (P.label s.2) (color s.1) (color s.1)) l)
        (Fin.append (extendPoints (P.point s.2 (Fin.tail u)) (r • u 0) t s.1) y)
  refine (Fintype.sum_prod_type f).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Stack.eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  have hp := unit_moving (r := r) (by linarith [ht.1,ht.2]) (hu 0)
  have hi := (P.cluster j (Fin.tail u) (fun a => hu a.succ)).join (split_window ht hp hy i).1
  have he := (target_snoc hn hG (Fin.snoc (P.label j) (color i)) (color i)
    l (centered_snoc hi)).trans
      (target_snoc hn hG (P.label j) (color i) (Fin.cons (color i) l) hi)
  rw [mul_assoc]
  exact congrArg (fun s : ℝ => outerWeight Δ B r t b i (u 0) *
    (P.factor j (Fin.tail u) * s)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
