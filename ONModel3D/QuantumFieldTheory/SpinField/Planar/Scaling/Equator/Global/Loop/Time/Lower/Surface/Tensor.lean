module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.SmallTime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Outer
import Mathlib.Topology.Connected.Clopen

/-! Realize a nested pair of bounded physical windows on separate tensor factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set Filter Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (Hilbert origin localNet realize observe Tested InRect rectangle samplePoint)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {hν : IsFreeBoundaryState betaChi ν}
  {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}

open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Entropy.PulseWord.Algebra (Apart Cyclic join Approximable)
open Splitting

variable {T : Translation (Hilbert hν hV ht)}
    (hgen : Generation hν hV ht) (hl : ExteriorTest hν hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet hν hV ht D) (origin hν hV ht))
    (hs : Speed T (localNet hν hV ht))
    (hT : Spatial T (localNet hν hV ht))
    (hv : ∀ p, T.op p (origin hν hV ht) = origin hν hV ht)
    (hc : ∀ s : ℝ, T.op (slice s 0) = Light.Plane.time hν hV ht s)
    (hz : ∀ x : Hilbert hν hV ht, (∀ s : ℝ, T.op (slice s 0) x = x) →
      ∀ y : ℂ, T.op (UniqueCFT.Geometry.Pulse.plane y) x = x)

private theorem apart_dual {D E : Set ℂ} (h : D ⊆ E) :
    Apart (localNet hν hV ht D) (localNet hν hV ht E).commutant := by
  change localNet hν hV ht D ≤ (localNet hν hV ht E).commutant.commutant
  rw [VonNeumannAlgebra.commutant_commutant]
  exact Light.Plane.localNet_mono hν hV ht h

include hl hcy in
theorem gap_cyclic {D E : Set ℂ} (hd : IsOpen D) (hD : Bornology.IsBounded D)
    (he : IsOpen E) (hne : E.Nonempty) (hi : closure D ⊆ E) :
    Cyclic (join (localNet hν hV ht D) (localNet hν hV ht E).commutant).commutant
      (origin hν hV ht) := by
  have hn : (E \ closure D).Nonempty := by
    by_contra h
    have hcl : closure D = E := hi.antisymm fun z hz => by_contra fun hc => h ⟨z,hz,hc⟩
    have hc : IsClopen (closure D) := ⟨isClosed_closure,hcl.symm ▸ he⟩
    exact hD.isCompact_closure.ne_univ (hc.eq_univ (hcl.symm ▸ hne))
  have hsep : Disjoint (E \ closure D) D :=
    disjoint_left.mpr fun _ hz hw => hz.2 (subset_closure hw)
  exact (hcy _ (he.sdiff isClosed_closure) hn).mono
    ((hl.apart hd hsep).join_right (apart_dual sdiff_subset))

include hgen hl hcy hs hT hv hc hz in
theorem window_tensor {D E : Set ℂ} (hd : IsOpen D) (hn : D.Nonempty)
    (he : IsOpen E) (hE : Bornology.IsBounded E) (hi : closure D ⊆ E) :
    ∃ e : Hilbert hν hV ht ≃ₗᵢ[ℂ] Product (Hilbert hν hV ht),
      ∀ a ∈ localNet hν hV ht D, ∀ b ∈ (localNet hν hV ht E).commutant,
      ∀ x, e (a (b x)) = rep a b (e x) := by
  have hDE : D ⊆ E := subset_closure.trans hi
  have hD := hE.subset hDE
  obtain ⟨C,F,ho,hC,hne,hDC,hf,hF,hCF,hFE⟩ := collar hD he (hn.mono hDE) hi
  have hCF' : C ⊆ F := subset_closure.trans hCF
  have hinfo := finite hν hV ht hgen hl ho hC hf hCF
  have hgap := gap_cyclic hl hcy ho hC.bounded hf (hne.mono hCF') hCF
  obtain ⟨δ,hδ,htr⟩ := Borchers.small_time hs hgen.generated (outer hgen hl hcy)
    hD ho hDC hF.bounded he hFE
  have hact (s : ℝ) (x : Hilbert hν hV ht) :
      (clockAxis hν hV ht).act s x = timeFlow T s x :=
    DFunLike.congr_fun (hc s).symm x
  have hv' (s : ℝ) : timeFlow T s (origin hν hV ht) = origin hν hV ht := hv _
  have hfar : Cyclic (localNet hν hV ht E).commutant (origin hν hV ht) :=
    (hcy (closure E)ᶜ isClosed_closure.isOpen_compl
      (nonempty_compl.mpr hE.isCompact_closure.ne_univ)).mono
        (hl.apart he (disjoint_compl_left.mono_right subset_closure))
  exact intertwine_of_finite hact hv' (time_unique hgen hl hcy hT hv hz)
    (Light.Plane.origin_norm hν hV ht) (apart_dual hDE) (apart_dual hCF')
    hδ htr hinfo hgap (hcy D hd hn) hfar

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
