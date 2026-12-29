module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Compare

/-! Give the actual marked table its spatial continuity. The labels
and the two original points are fixed. Only the grid position of one
fresh stress changes, and its center is separated at the base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter QFTInfra.Foundation
open scoped Topology
open Delete.Exterior.Packing renaming sites → insertionSites
open Stress.Fixed.Gap.Report renaming Test → TestBound
open NonGaussian.Threshold (free_at_chi)

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι} {Z : Experiment ι}
    {A B C : ℝ} {p d : ℕ} {s : Marks} {t : ℝ} {j : Fin 3} {y : Point 2}

def RegularTime (Z : Experiment ι) (t : ℝ) : Prop :=
  |t| ≤ Z.unit ∧ ∀ a b, Z.unit/2 * dist a b ≤
    dist (travel Z.origin Z.unit t a) (travel Z.origin Z.unit t b)

theorem Fits.sample (h : Z.Fits l p d A B C) (hd : Distinct s) (hi : Within shell s)
    (ht : Z.RegularTime t) :
    ∀ᶠ i in l, Sample (Z.W i) s (C/(Z.unit/100)^3)
      (max (A/(Z.unit/100)^p) (B/(Z.unit/100)^d)) (Z.read s t i) :=
  sample_ordered (x := Z.centers s t) (T := fun k => Z.T (s.get k).2)
    h.grows h.positive h.small ht.1 hi h.gap ht.2 (order s hd) h.away (h.positions hd t)
    h.near h.far (fun k => h.stress (s.get k).2)

theorem Fits.limit (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t) :
    Tendsto (Z.read s t) (U : Filter ι) (𝓝 (limUnder (U : Filter ι) (Z.read s t))) := by
  obtain ⟨K,hK,hc⟩ := exterior_bound free_at_chi hb
  have hu := h.positive
  exact (sample_limit (h.sample hd hi ht) hw hc hK
    (le_trans (by positivity) (le_max_left ..))).1

theorem same (Z : Experiment ι) (s : Marks) (y z : Point 2) (j : Fin 3) (i : ι) :
    Z.letters ((y,j)::s) i = Z.letters ((z,j)::s) i := by
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => rfl

theorem positioned (Z : Experiment ι) (s : Marks) (j : Fin 3) (t : ℝ)
    (k : Fin (s.length+1+2)) : Continuous (fun z => Z.site ((z,j)::s) t k) := by
  cases k using Fin.cases with
  | zero => exact continuous_const
  | succ k =>
    cases k using Fin.cases with
    | zero => exact continuous_const
    | succ k =>
      cases k using Fin.cases with
      | zero => exact travel_continuous _ _ _
      | succ k => exact continuous_const (y := travel Z.origin Z.unit t (s.get k).1)

theorem Fits.entry (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t)
    (j : Fin 3) (hy : y ∈ shell) (he : y ∉ insertionSites s) :
    ContinuousAt (fun z => limUnder (U : Filter ι) (Z.read ((z,j)::s) t)) y := by
  obtain ⟨r,hr,hu,hg⟩ := h.clear (hd.push he j) (hi.push hy j) ht.1 ht.2
  refine continuous_value (z := fun z => Z.centers ((z,j)::s) t)
    (p := fun z => Z.site ((z,j)::s) t) (X := Z.letters ((y,j)::s))
    hb h.grows hw (h.priced hA hB hC _) hr hu hg
    (fun k => (positioned Z s j t k).continuousAt)
    (.of_forall fun z => h.placed ((z,j)::s) t) ?_
  have ho : IsOpen shell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hz : (↑(insertionSites s) : Set (Point 2))ᶜ ∈ 𝓝 y :=
    (insertionSites s).finite_toSet.isClosed.isOpen_compl.mem_nhds he
  filter_upwards [ho.mem_nhds hy,hz] with z h₁ h₂
  refine (h.limit hb hw hA (hd.push h₂ j) (hi.push h₁ j) ht).congr fun i => ?_
  rw [read,same Z s z y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
