module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Normalize

/-! Remove all pieces meeting a prescribed root, keeping the original
contact rule for subsequent elimination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X]

def remaining (hg : g.S = pieces g.H univ) (r : Finset g.X) : Portion g where
  roots := r
  domain := pieces g.H (univ \ r)
  inside := by
    rw [hg]
    intro i hi
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(mem_filter.mp hi).2⟩
  complete := by
    rw [hg]
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(mem_filter.mp ha).2⟩
    intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _,fun he => hb _ he _ hz (g.H.self z)⟩

omit [Fintype g.X] in
theorem group_prod (s : Finset g.X) (f : g.X → ℝ) :
    (∏ i ∈ s, (1+f i)) = ∑ t ∈ g.G.families (pieces g.H s), ∏ i ∈ cover t, f i := by
  rw [prod_one_add,regroup g.H s (fun t => ∏ i ∈ t, f i) (prod_empty) (fun _ _ _ _ h =>
    prod_union h.disjoint)]
  refine sum_congr rfl fun t ht => ?_
  exact Pack.product ht (fun u => ∏ i ∈ u, f i) (prod_empty) (fun _ _ _ _ h =>
    prod_union h.disjoint)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Use one function for each retained letter after reflection. Its
extension outside the sampled probes is immaterial. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory Critical
open Spherical.Pressure
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {μ : FieldLaw 2} {Δ : ℝ} {x : V} {φ : Pair g}

structure Sheet (X : Type) where
  read : X → (Probe → ℝ) → ℝ
  M : ℝ
  measurable : ∀ i, Measurable (read i)
  bound : ∀ i p, ‖read i p‖ ≤ M

namespace Sheet

variable {X : Type} (a : Sheet X)

def row (s : Finset X) (p : Probe → ℝ) := ∏ i ∈ s, a.read i p

def pay (s : Finset X) (p : Probe → ℝ) := ∏ i ∈ s, (1+a.read i p)

theorem measurable_pay (s : Finset X) : Measurable (a.pay s) :=
  Finset.measurable_fun_prod _ fun i _ => measurable_const.add (a.measurable i)

def term (μ : FieldLaw 2) (Δ : ℝ) (s t : Finset X) :=
  ∫ ω, a.row s (Reflection.read (reflectedAt Δ) ω) *
    a.row t (Reflection.read direct ω) ∂μ.toMeasure

theorem integrable (μ : FieldLaw 2) (Δ : ℝ) (s t : Finset X) :
    Integrable (fun ω => a.row s (Reflection.read (reflectedAt Δ) ω) *
      a.row t (Reflection.read direct ω)) μ.toMeasure := by
  have hm (u : Finset X) : Measurable (a.row u) :=
    Finset.measurable_fun_prod _ fun i _ => a.measurable i
  have hb (u : Finset X) (p : Probe → ℝ) : ‖a.row u p‖ ≤ a.M^u.card := by
    rw [row,norm_prod,← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => a.bound i p
  refine (integrable_const (μ := μ.toMeasure) (a.M^s.card * a.M^t.card)).mono'
    (((hm s).comp (Reflection.measurable_read _)).mul
      ((hm t).comp (Reflection.measurable_read _))).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans (hb s (Reflection.read (reflectedAt Δ) ω)))

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! The physical two-sheet reading needs to be known only on products
of compatible graphs, with arbitrary omissions from the kept cells. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory Critical
open Spherical.Pressure
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {μ : FieldLaw 2} {Δ : ℝ} {x : V} {φ : Pair g}

namespace Sheet

variable (a : Sheet g.X) (hg : g.S = pieces g.H univ) (r : Finset g.X)

omit [Fintype g.X] in
theorem expand (s : Finset g.X) (μ : FieldLaw 2) (Δ : ℝ) :
    common (a.pay s) μ Δ = ∑ t ∈ g.G.families (pieces g.H s),
      ∑ u ∈ g.G.families (pieces g.H s), a.term μ Δ (cover t) (cover u) := by
  let F := g.G.families (pieces g.H s)
  have he (p : Probe → ℝ) : a.pay s p = ∑ t ∈ F, a.row (cover t) p :=
    group_prod (g := g) s (fun i => a.read i p)
  simp_rw [common,he,sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _
    (fun u _ => a.integrable μ Δ (cover t) (cover u)))]
  exact sum_congr rfl fun t _ => integral_finsetSum _
    (fun u _ => a.integrable μ Δ (cover t) (cover u))

theorem joint (he : ∀ t ∈ g.G.families (pieces g.H (univ \ r)),
    ∀ u ∈ g.G.families (pieces g.H (univ \ r)),
    φ (∏ i ∈ t, g.graph x i) (∏ i ∈ u, g.graph x i) =
      (a.term μ Δ (cover t) (cover u) : ℂ)) :
    φ (partition g x (remaining hg r)) (partition g x (remaining hg r)) =
      (common (a.pay (univ \ r)) μ Δ : ℂ) := by
  rw [a.expand (g := g)]
  unfold partition Gas.partition
  rw [map_sum φ,LinearMap.sum_apply]
  simp only [map_sum,Complex.ofReal_sum]
  exact sum_congr rfl fun t ht => sum_congr rfl (he t ht)

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
