module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Cut

/-! The slit comparison extends to any two positive sources with the
same limiting plane vectors. First extend the early source while the
late source is fixed, then extend the late source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

open Selection.Threshold (Fiber)
open Cone (Realizes Member)
open Positive.Cross (Frame)

variable {ι : Type*} {l : Filter ι} {P : Fiber}
    {A B : Frame P l} {v w R S : ι → State} {x y : P.E}

variable {p q p' q' : ι → ℤ}
    {F F' V V' Y Y' : ι → Observable}

/-- A uniformly bounded observation in the closed time slab. -/
def Middle (l : Filter ι) (p q : ι → ℤ) (F : ι → Observable) : Prop :=
  ∀ᶠ i in l, p i ≤ q i ∧ (∀ σ, |F i σ| ≤ 1) ∧
    DependsOn (F i) (Stiffness.Markov.upper 2 (p i) ∩ Stiffness.Markov.lower 2 (q i))

structure Left (A : Frame P l) (p : ι → ℤ) (V : ι → Observable) (x : P.E) : Prop where
  positive : ∀ᶠ i in l, ∀ σ, 0 ≤ V i σ
  early : ∀ᶠ i in l, DependsOn (V i) (Stiffness.Markov.lower 2 (p i))
  limit : Realizes A (fun i => forecast (p i) (V i)) x

structure Right (A : Frame P l) (q : ι → ℤ) (V : ι → Observable) (x : P.E) : Prop where
  positive : ∀ᶠ i in l, ∀ σ, 0 ≤ V i σ
  late : ∀ᶠ i in l, DependsOn (V i) (Stiffness.Markov.upper 2 (q i))
  limit : Realizes A (fun i => forecast (q i) (V i)) x

def cross (p : ι → ℤ) (F V : ι → Observable) (i : ι) :=
  forecast (p i) (F i * V i)

theorem Left.limited (hv : Left A p V x) (hf : Middle l p q F) :
    Limited l (cross q F V) := by
  obtain ⟨b,hb,ht⟩ := Member.bounded (F := A) ⟨x,hv.limit⟩
  refine ⟨b,hb,?_⟩
  filter_upwards [hv.positive,hv.early,hf,ht] with i hp hx hs hi
  exact (dominate hp hs.2.1 _).trans ((later hx hs.1).trans hi)

theorem Right.limited (hv : Right A q V x) (hf : Middle l p q F) :
    Limited l (cross p F V) := by
  obtain ⟨b,hb,ht⟩ := Member.bounded (F := A) ⟨x,hv.limit⟩
  refine ⟨b,hb,?_⟩
  filter_upwards [hv.positive,hv.late,hf,ht] with i hp hx hs hi
  exact (dominate hp hs.2.1 _).trans ((earlier hx hs.1).trans hi)

theorem compare_left (hf : Middle l p q F) (hv : Left A p V x) (hy : Right A q Y y) :
    (fun i => score (V i) (F i) (Y i)) =ᶠ[l]
      fun i => ⟪forecast (p i) (V i),cross p F Y i⟫_ℝ := by
  filter_upwards [hf,hv.early,hy.late] with i hi h₁ h₂
  exact score_left h₁ (h₂.mono fun z hz => hi.1.trans hz) (hi.2.2.mono Set.inter_subset_left)

theorem compare_right (hf : Middle l p q F) (hv : Left A p V x) (hy : Right A q Y y) :
    (fun i => score (V i) (F i) (Y i)) =ᶠ[l]
      fun i => ⟪forecast (q i) (Y i),cross q F V i⟫_ℝ := by
  filter_upwards [hf,hv.early,hy.late] with i hi h₁ h₂
  exact score_right (h₁.mono fun z hz => le_trans hz hi.1) h₂ (hi.2.2.mono Set.inter_subset_right)

theorem replace {D E : Set P.E}
    (hf : Middle l p q F) (hg : Middle l p' q' F')
    (hv : Left A p V x) (hv' : Left B p' V' x) (hy : Right A q Y y) (hy' : Right B q' Y' y)
    (hx : x ∈ (Submodule.span ℝ D).topologicalClosure)
    (he : y ∈ (Submodule.span ℝ E).topologicalClosure)
    (h : ∀ z ∈ E, ∃ W W', Right A q W z ∧ Right B q' W' z ∧
      ∀ u ∈ D, ∃ H H', Left A p H u ∧ Left B p' H' u ∧
        Tendsto (fun i => score (H' i) (F' i) (W' i) - score (H i) (F i) (W i)) l (𝓝 0)) :
    Tendsto (fun i => score (V' i) (F' i) (Y' i) - score (V i) (F i) (Y i)) l (𝓝 0) := by
  refine (Compare.dense (hv.limited hf) (hv'.limited hg) ?_ he hy.limit hy'.limit).congr'
    (((compare_right hg hv' hy').sub (compare_right hf hv hy)).symm)
  intro z hz
  obtain ⟨W,W',hw,hw',hu⟩ := h z hz
  refine ⟨_,_,hw.limit,hw'.limit,?_⟩
  refine ((Compare.dense (hw.limited hf) (hw'.limited hg) ?_ hx hv.limit hv'.limit).congr'
    ((compare_left hg hv' hw').sub (compare_left hf hv hw)).symm).congr'
    ((compare_right hg hv' hw').sub (compare_right hf hv hw))
  intro u hu'
  obtain ⟨H,H',hh,hh',ht⟩ := hu u hu'
  exact ⟨_,_,hh.limit,hh'.limit,ht.congr'
    ((compare_left hg hh' hw').sub (compare_left hf hh hw))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
