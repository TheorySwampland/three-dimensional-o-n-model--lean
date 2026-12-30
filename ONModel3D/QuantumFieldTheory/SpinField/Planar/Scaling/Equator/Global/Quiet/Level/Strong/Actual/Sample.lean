module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Record.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local
import Mathlib.Topology.MetricSpace.Thickening

/-! A patch containing every sampled interior point realizes operators
in an arbitrary open set. Duality gives recovery on both sides even
when the lattice points on the boundary are assigned freely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Loop.Time
open Light (Index Patch)
open Light.Plane (realize localNet samplePoint)
open NonGaussian (betaChi)
open Equator.Plane (layer block_mono block_sdiff)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν} {hV : (V : Filter Index) ≤ Light.mesh U}
    {ht : Tendsto t U atTop}

open Light.Recover (Localized outside)
open Metric

def sampled (P : Patch) (p : Index) : VonNeumannAlgebra (Light.Wave.Layer p) :=
  regionWithin (Patch.total p) (P.bits p)

variable {P : Patch} {D : Set ℂ}

theorem sampled_outside (P : Patch) (p : Index) (hp : P.bits p ⊆ Patch.total p) :
    sampled (outside P) p = (sampled P p).commutant := by
  have hb : (outside P).bits p = Patch.total p \ P.bits p := block_sdiff _ _ _
  rw [sampled,sampled,hb,regionWithin_eq hp,regionWithin_eq Finset.sdiff_subset,
    Region.commutant]

theorem Local.of_patch {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : H →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer}
    {A : VonNeumannAlgebra H} (h : Localized V J P A) : Local J A (sampled P) := by
  intro Y hY
  apply h
  filter_upwards [hY] with p hy hs X
  rw [sampled,regionWithin_eq hs] at hy
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hy _ (Region.basic hs X)).symm

theorem local_patch (he : Lower.Surface.ExteriorTest hν hV ht) (hd : IsOpen D)
    (hp : ∀ᶠ p : Index in V, P.bits p ⊆ Patch.total p)
    (hi : ∀ᶠ p : Index in V, ∀ y ∈ layer p.2.1,
      samplePoint t p.1 y ∈ D → y ∈ P p.1 p.2.1) :
    Local (realize hν hV ht) (localNet hν hV ht D) (sampled P) := by
  apply Local.of_patch
  apply Light.Plane.localized hν hV ht hp
  rintro Q X Y ⟨a,b,hab,hQ⟩ hX hY
  obtain ⟨δ,hδ,hδ'⟩ := (Light.Plane.compact_rectangle a b).exists_cthickening_subset_open hd hab
  apply he.commute hδ hQ _ hX hY
  filter_upwards [hi] with p hi y hy z hz
  by_contra! hd'
  have ha := hδ' (mem_cthickening_of_dist_le _ z δ _ hz hd'.le)
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hy
  exact hn (hi y hm ha)

theorem matches_patch (he : Lower.Surface.ExteriorTest hν hV ht) (hd : IsOpen D)
    (hdual : (localNet hν hV ht (closure D)ᶜ).commutant = localNet hν hV ht D)
    (hp : ∀ᶠ p : Index in V, P.bits p ⊆ Patch.total p)
    (hi : ∀ᶠ p : Index in V, ∀ y ∈ layer p.2.1,
      samplePoint t p.1 y ∈ D → y ∈ P p.1 p.2.1)
    (ho : ∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, samplePoint t p.1 y ∈ closure D) :
    Matches (realize hν hV ht) (localNet hν hV ht D) (sampled P) := by
  refine ⟨local_patch he hd hp hi,?_⟩
  rw [← hdual,VonNeumannAlgebra.commutant_commutant]
  have hq : ∀ᶠ p : Index in V, (outside P).bits p ⊆ Patch.total p :=
    .of_forall fun _ => block_mono le_rfl Finset.sdiff_subset
  have hi' : ∀ᶠ p : Index in V, ∀ y ∈ layer p.2.1,
      samplePoint t p.1 y ∈ (closure D)ᶜ → y ∈ outside P p.1 p.2.1 := by
    filter_upwards [ho] with p hh y hy hn
    exact Finset.mem_sdiff.mpr ⟨hy,fun he => hn (hh y he)⟩
  intro Y hY
  apply local_patch he isClosed_closure.isOpen_compl hq hi'
  filter_upwards [hp,hY] with p hs hy
  rw [sampled_outside _ _ hs]
  exact hy

open scoped Classical in
def zone (t : ℕ → ℝ) (D : Set ℂ) : Patch :=
  fun i n => (layer n).filter (fun y => samplePoint t i y ∈ D)

theorem mem_zone {i n : ℕ} {y : Sweep.Site} :
    y ∈ zone t D i n ↔ y ∈ layer n ∧ samplePoint t i y ∈ D := by
  classical
  exact Finset.mem_filter

theorem zone_sub (t : ℕ → ℝ) (D : Set ℂ) (p : Index) :
    (zone t D).bits p ⊆ Patch.total p :=
  block_mono le_rfl (fun _ hy => (mem_zone.mp hy).1)

theorem local_zone (he : Lower.Surface.ExteriorTest hν hV ht) (hd : IsOpen D) :
    Local (realize hν hV ht) (localNet hν hV ht D) (sampled (zone t D)) :=
  local_patch he hd (.of_forall (zone_sub t D))
    (.of_forall fun _ _ hy hs => mem_zone.mpr ⟨hy,hs⟩)

theorem matches_zone (he : Lower.Surface.ExteriorTest hν hV ht) (hd : IsOpen D)
    (hdual : (localNet hν hV ht (closure D)ᶜ).commutant = localNet hν hV ht D)
    {E : Set ℂ} (hi : D ⊆ E) (ho : E ⊆ closure D) :
    Matches (realize hν hV ht) (localNet hν hV ht D) (sampled (zone t E)) :=
  matches_patch he hd hdual (.of_forall (zone_sub t E))
    (.of_forall fun _ _ hy hs => mem_zone.mpr ⟨hy,hi hs⟩)
    (.of_forall fun _ _ hy => ho (mem_zone.mp hy).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
