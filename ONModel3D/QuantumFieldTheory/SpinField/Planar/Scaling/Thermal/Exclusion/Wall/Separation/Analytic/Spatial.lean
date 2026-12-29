module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Regular

/-! A new point may approach the edge of the admissible set. Use
first predictions for all distinct configurations to obtain actual
limits on both sides, and the lattice variation estimate at the edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory
open scoped Topology
open Delete.Exterior.Packing (History sites_cons)
open Delete.Exterior.Packing renaming sites → insertionSites
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {E J ι : Type*} [NormedAddCommGroup E] {s : Slots E J} {c M D t : ℝ}
    {U : Ultrafilter ι} {A : Set E} {W : ι → Stress.Fixed.Observable} {N : ι → ℝ}
    {F : Slots E J → ℝ → ι → ℝ} {y : E} {j : J}

def Distinct (s : Slots E J) := (s.map Prod.fst).Nodup

omit [NormedAddCommGroup E] in
theorem Distinct.push (h : Distinct s) (hy : y ∉ insertionSites s) (j : J) :
    Distinct ((y,j)::s) := by
  simpa [Distinct,insertionSites] using And.intro hy h

theorem distinct (hc : 0 < c) (hs : History c s) : Distinct s := by
  induction s with
  | nil => simp [Distinct]
  | cons p s ih =>
    obtain ⟨y,j⟩ := p
    rw [History] at hs
    exact (ih hs.1).push (hs.2.new hc) j

theorem continuous_entry (ht : Current.BoundedTwist) (hn : Tendsto N (U : Filter ι) atTop)
    (hW : ∀ i, TestBound (W i) 1) (hd : 0 ≤ D) (ho : IsOpen A)
    (hf : ∀ u, Distinct u → Within A u →
      ∀ᶠ i in (U : Filter ι), Sample (W i) u M D (F u t i))
    (hs : Distinct s) (hi : Within A s) (hy : y ∈ A) (he : y ∉ insertionSites s)
    (hp : Walk.Spatial (U : Filter ι) N (fun z => F ((z,j)::s) t) y) :
    ContinuousAt (fun z => limUnder (U : Filter ι) (F ((z,j)::s) t)) y := by
  obtain ⟨C,hC,hb⟩ := exterior_bound free_at_chi ht
  apply hp.continuous hn
  have hz : (↑(insertionSites s) : Set E)ᶜ ∈ 𝓝 y :=
    (insertionSites s).finite_toSet.isClosed.isOpen_compl.mem_nhds he
  filter_upwards [ho.mem_nhds hy,hz] with z h₁ h₂
  exact (sample_limit (hf _ (hs.push h₂ j) (hi.push h₁ j)) hW hb hC hd).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
