module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Collect

/-! Read any initial array that factors on non-touching supports.
Only connected coordinates have to be stored in the pressure canvas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Reference Translation.Vacuum
open Atlas (Cell)
open Pressure.Geometry
open Network.Flow
open Spherical.Projection.Registration (Model)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p D r : ℝ}

local notation "W₀" => Spherical.Projection.Carrier.Common E
local notation "V₀" => Body n ha (Spherical.Projection.Carrier.Common E)
local notation "R" => Convolution.Space M r
local notation "H" => (contact n A ha)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000

variable {x : Record n ha (Spherical.Projection.Carrier.Common E)}
    {hb : 0 < b} {φ : Convolution.Space M r →ₗ[ℝ] ℝ}
    (h : Measures x hb p D k φ)

private def combine {I : Type*} (s t : Finset I) := s ∪ t

private theorem combine_eq {I : Type*} [d : DecidableEq I] (s t : Finset I) :
    combine s t = s ∪ t := by
  have hd : d = fun i j => Classical.propDecidable (i = j) := Subsingleton.elim ..
  subst d
  rfl

include h in
theorem Measures.split (v : V₀) (g : Finset (Cell n) → R) (h₀ : g ∅ = 1)
    (hg : ∀ s t, (H).Apart s t → g (s ∪ t) = g s * g t)
    (he : ∀ i ∈ active n A ha,
      unscale M r x.width b p k i (Record.coordinate i v) = g i) :
    x.layer.Z v = ∑ t ∈ univ.powerset, φ (g t) := by
  rw [h.partition]
  have hh : ∀ u v, (H).Apart u v → g (combine u v) = g u * g v := by
    intro u v huv
    rw [combine_eq, hg u v huv]
  conv_rhs => rw [← map_sum,regroup (H) univ g h₀ (fun u _ v _ huv => hh u v huv),
    Gas.partition,map_sum]
  refine sum_congr rfl fun t ht => congrArg φ (prod_congr rfl fun i hi => ?_)
  exact he i ((x.layer.G.mem_families.mp ht).1 hi)

section Single

variable {I B : Type*} [CommRing B] {G : Gas I} {s t : Finset I}

def isolate (G : Gas I) (f : I → B) (s : Finset I) :=
  if G.Allowed s then ∏ i ∈ s, f i else 0

theorem isolate_empty (G : Gas I) (f : I → B) : isolate G f ∅ = 1 := by
  have he : G.Allowed ∅ := by simp [Gas.Allowed]
  rw [isolate,ite_eq_left he,prod_empty]

theorem isolate_separate (f : I → B) (h : G.Apart s t) :
    isolate G f (s ∪ t) = isolate G f s * isolate G f t := by
  have he : G.Allowed (s ∪ t) ↔ G.Allowed s ∧ G.Allowed t :=
    ⟨fun ha => ⟨ha.mono subset_union_left,ha.mono subset_union_right⟩,
      fun ha => ha.1.union ha.2 h⟩
  have hd : Disjoint s t := disjoint_left.mpr fun i hi hj => h i hi i hj (G.self i)
  unfold isolate
  rw [he,prod_union hd]
  by_cases hs : G.Allowed s
  · by_cases ht : G.Allowed t <;> simp [hs,ht]
  simp [hs]

theorem isolate_connected (h : G.Connected s) (hs : ∀ i, s ≠ {i}) (f : I → B) :
    isolate G f s = 0 := by
  refine ite_eq_right ?_
  intro ha
  obtain ⟨i,hi⟩ := h.1
  have he : s = {i} ∪ s.erase i := by rw [singleton_union,insert_erase hi]
  have ht : (s.erase i).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,union_empty] at he
    exact hs _ he
  refine h.2 _ _ (singleton_nonempty i) ht he ?_
  intro j hj k hk h'
  rw [mem_singleton.mp hj] at h'
  exact (mem_erase.mp hk).1 (ha _ (mem_erase.mp hk).2 _ hi (G.symm h'))

theorem isolate_single (G : Gas I) (f : I → B) (i : I) : isolate G f {i} = f i := by
  have h : G.Allowed {i} := fun _ hx _ hy _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  rw [isolate,ite_eq_left h,prod_singleton]

end Single

include h in
theorem Measures.singletons (v : V₀) (g : Cell n → R)
    (he : ∀ j, unscale M r x.width b p k {j} (Record.coordinate {j} v) = g j)
    (hz : ∀ i ∈ active n A ha, (∀ j, i ≠ {j}) → Record.coordinate i v = 0) :
    x.layer.Z v = ∑ t ∈ univ.powerset, φ (isolate (H) g t) := by
  refine h.split v _ (isolate_empty _ _) (fun i j hij => ?_) ?_
  · rw [← combine_eq]
    exact isolate_separate g hij
  intro i hi
  by_cases hs : ∃ j, i = {j}
  · obtain ⟨j,rfl⟩ := hs
    rw [isolate_single,he]
  push Not at hs
  rw [isolate_connected (active_connected i hi) hs g,hz i hi hs,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
