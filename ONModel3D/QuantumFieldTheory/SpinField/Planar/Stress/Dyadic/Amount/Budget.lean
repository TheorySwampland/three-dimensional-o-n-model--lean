module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Cover

/-!
# Information budgets for the two removal comparisons

A single spin window controls all pairs and triangles with a common
root. In the outer part of the enlarged table the missing information
comes from just the one marked sensor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

open Height.Distance

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (ω : Sample) (k : Label)

def removalBudget (a : Bool) (S T : Finset Label) (e : ↥T ↪ ↥S)
    (B : Finset Site) (E : ℝ) : Prop :=
  Budget N.k N.D (fun x => 2 * Trim.spinInformation ν e
    ((N.family W ν r ω k a S).signal_measurable x)
    ((N.family W ν r ω k a T).signal_measurable x) B) E

def nearBudget (S : Finset Label) (i : ↥S) (E : ℝ) : Prop :=
  N.removalBudget W ν r ω k (!k.1) S (N.focus ω S i)
    (N.includeFocus ω S i) (N.zone r ω i true) E

def farBudget (E : ℝ) : Prop :=
  N.removalBudget W ν r ω k (!k.1) (N.enlarged ω k) (N.patch ω k)
    (N.oldEntry ω k) (N.zone r ω k false) E

structure SplitBudget (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  large : ∀ i : ↥(N.enlarged ω k), i.val ∈ N.cut ω k →
    N.nearBudget W ν r ω k (N.enlarged ω k) i E
  patch : ∀ i : ↥(N.patch ω k), i.val ∈ N.cut ω k →
    N.nearBudget W ν r ω k (N.patch ω k) i E
  distant : N.farBudget W ν r ω k E

variable {N ν r ω k} {S T : Finset Label} {a b inner : Bool} {n : ℕ}
    {q : Fin n → ↥T} {i : Label}

theorem Separated.family_tuple (h : N.Separated r ω b i inner S T q) (ν : Grid.Law)
    (k : Label) (a : Bool) (x : Profile) (g : Fin n → Posterior.Axis) :
    let U := N.family W ν r ω k a T
    DependsOn (Posterior.Cluster.tuple (U.signal x) (U.velocity x) q g)
      (N.zone r ω i inner : Set Site) := by
  intro U
  refine Height.Endpoint.tuple_depends ?_ ?_
  · intro j c σ τ he
    exact (N.family_support W ν r ω k a T (q j) x).1 c fun u hu => he u (h.measured j hu)
  · intro j c σ τ he
    exact (N.family_support W ν r ω k a T (q j) x).2 (g j) c fun u hu =>
      he u (h.measured j hu)

variable (N ν r ω k)

/-- Geometry for the replacement of a row. The complete color is
independent of the mark. All discarded signals are supported on the
other side of the guarded annulus. -/
structure Removal (i : Label) (inner : Bool) (S T : Finset Label) (e : ↥T ↪ ↥S) : Prop where
  selected : S ⊆ N.enlarged ω k
  same : ∀ j, (e j).val = j.val
  complete : N.Complete ω (!k.1) i T
  discarded : ∀ j ∈ S, j ∉ T → N.footprint r ω j ⊆ N.zone r ω i (!inner)

theorem near_removal (hs : N.patch ω k ⊆ S) (ht : S ⊆ N.enlarged ω k)
    (i : ↥S) (hi : i.val ∈ N.cut ω k) :
    N.Removal r ω k i true S (N.focus ω S i) (N.includeFocus ω S i) := by
  refine ⟨ht,fun _ => rfl,N.complete_focus hi hs i.property,?_⟩
  intro j hj hn x hx
  have hu : j ∉ N.cut ω i := fun h => hn (Finset.mem_inter.mpr ⟨hj,h⟩)
  exact (N.outer_zone _ _ _ _).mpr
    ⟨(N.mem_footprint.mp hx).1,N.omitted_outside hu hx⟩

theorem far_removal :
    N.Removal r ω k k false (N.enlarged ω k) (N.patch ω k) (N.oldEntry ω k) := by
  refine ⟨Finset.Subset.refl _,fun _ => rfl,N.complete_patch (N.cut_self ω k),?_⟩
  intro j hj hn x hx
  have he := Finset.eq_of_mem_insert_of_notMem hj hn
  subst j
  exact (N.inner_zone _ _ _ _).mpr
    ⟨(N.mem_footprint.mp hx).1,N.footprint_self r ω k hx⟩

theorem splitBudget_of_removal {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ (i : Label) (inner : Bool) (S T : Finset Label) (e : ↥T ↪ ↥S),
      N.Removal r ω k i inner S T e →
        N.removalBudget W ν r ω k (!k.1) S T e (N.zone r ω i inner) E) :
    N.SplitBudget W ν r ω k E := by
  refine ⟨hE,?_,?_,h _ _ _ _ _ (N.far_removal r ω k)⟩
  · intro i hi
    exact h _ _ _ _ _ (N.near_removal r ω k (Finset.subset_insert _ _)
      (Finset.Subset.refl _) i hi)
  · intro i hi
    exact h _ _ _ _ _ (N.near_removal r ω k (Finset.Subset.refl _)
      (Finset.subset_insert _ _) i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
