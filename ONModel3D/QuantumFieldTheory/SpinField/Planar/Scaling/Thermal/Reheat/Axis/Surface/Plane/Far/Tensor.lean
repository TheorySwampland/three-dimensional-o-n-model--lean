module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Tensor

/-! The unique translation-invariant vector and finite mutual
information furnish a tensor product for nested thermal windows. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far

open Filter hiding join
open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Set Metric Real
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Entropy.PulseWord.Algebra (Apart Cyclic join Approximable)
open Lower.Splitting
open Lower.Surface (Spatial slice fixed_unique collar timeFlow)
open Surface.Plane.Duality (ExteriorTest)

variable {χ : ℕ → Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem time_unique
    {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}
    (hm : Tendsto (fun i => exp (t i) * Thermal.m (χ i)) U (𝓝 0))
    (hgen : Generation t (realize χ hV ht)) (hl : ExteriorTest χ hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet χ hV ht D) (origin χ hV ht))
    {T : Translation (Hilbert χ hV ht)} (hT : Spatial T (localNet χ hV ht))
    (hv : ∀ p, T.op p (origin χ hV ht) = origin χ hV ht)
    (hz : ∀ x : Hilbert χ hV ht, (∀ s : ℝ, T.op (slice s 0) x = x) →
      ∀ y : ℂ, T.op (UniqueCFT.Geometry.Pulse.plane y) x = x)
    (x : Hilbert χ hV ht) (hx : ∀ s : ℝ, T.op (slice s 0) x = x) :
    x = inner ℂ (origin χ hV ht) x • origin χ hV ht :=
  fixed_unique hgen.generated hT (fun hd hdis => hl.apart hd hdis)
    (irreducible hm hgen hl hcy) (hcy _ isOpen_ball (nonempty_ball.mpr one_pos))
    (origin_norm χ hV ht) hv (hz x hx)

variable {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}
    (hm : Tendsto (fun i => exp (t i) * Thermal.m (χ i)) U (𝓝 0))
variable {T : Translation (Hilbert χ hV ht)}
    (hgen : Generation t (realize χ hV ht)) (hl : ExteriorTest χ hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet χ hV ht D) (origin χ hV ht))
    (hs : Lower.Surface.Speed T (localNet χ hV ht))
    (hT : Spatial T (localNet χ hV ht))
    (hv : ∀ p, T.op p (origin χ hV ht) = origin χ hV ht)
    (hc : ∀ s : ℝ, T.op (slice s 0) = time χ hV ht s)
    (hz : ∀ x : Hilbert χ hV ht, (∀ s : ℝ, T.op (slice s 0) x = x) →
      ∀ y : ℂ, T.op (UniqueCFT.Geometry.Pulse.plane y) x = x)

private theorem apart_dual {D E : Set ℂ} (h : D ⊆ E) :
    Apart (localNet χ hV ht D) (localNet χ hV ht E).commutant := by
  change localNet χ hV ht D ≤ (localNet χ hV ht E).commutant.commutant
  rw [VonNeumannAlgebra.commutant_commutant]
  exact localNet_mono χ hV ht h

include hl hcy in
theorem gap_cyclic {D E : Set ℂ} (hd : IsOpen D) (hD : Bornology.IsBounded D)
    (he : IsOpen E) (hne : E.Nonempty) (hi : closure D ⊆ E) :
    Cyclic (join (localNet χ hV ht D) (localNet χ hV ht E).commutant).commutant
      (origin χ hV ht) := by
  have hn : (E \ closure D).Nonempty := by
    by_contra h
    have hcl : closure D = E := hi.antisymm fun z hz => by_contra fun hc => h ⟨z,hz,hc⟩
    have hc : IsClopen (closure D) := ⟨isClosed_closure,hcl.symm ▸ he⟩
    exact hD.isCompact_closure.ne_univ (hc.eq_univ (hcl.symm ▸ hne))
  have hsep : Disjoint (E \ closure D) D :=
    disjoint_left.mpr fun _ hz hw => hz.2 (subset_closure hw)
  exact (hcy _ (he.sdiff isClosed_closure) hn).mono
    ((hl.apart hd hsep).join_right (apart_dual sdiff_subset))

include hm hgen hl hcy hs hT hv hc hz in
theorem window_tensor {D E : Set ℂ} (hd : IsOpen D) (hn : D.Nonempty)
    (he : IsOpen E) (hE : Bornology.IsBounded E) (hi : closure D ⊆ E) :
    ∃ e : Hilbert χ hV ht ≃ₗᵢ[ℂ] Product (Hilbert χ hV ht),
      ∀ a ∈ localNet χ hV ht D, ∀ b ∈ (localNet χ hV ht E).commutant,
      ∀ x, e (a (b x)) = rep a b (e x) := by
  have hDE : D ⊆ E := subset_closure.trans hi
  have hD := hE.subset hDE
  obtain ⟨C,F,ho,hC,hne,hDC,hf,hF,hCF,hFE⟩ := collar hD he (hn.mono hDE) hi
  have hCF' : C ⊆ F := subset_closure.trans hCF
  have hinfo := finite hV ht hm hgen hl ho hC hf hCF
  have hgap := gap_cyclic hl hcy ho hC.bounded hf (hne.mono hCF') hCF
  obtain ⟨δ,hδ,htr⟩ := Lower.Borchers.small_time hs hgen.generated (outer hm hgen hl hcy)
    hD ho hDC hF.bounded he hFE
  have hact (s : ℝ) (x : Hilbert χ hV ht) :
      (Speed.Crossing.clockAxis χ hV ht).act s x = timeFlow T s x :=
    DFunLike.congr_fun (hc s).symm x
  have hv' (s : ℝ) : timeFlow T s (origin χ hV ht) = origin χ hV ht := hv _
  have hfar : Cyclic (localNet χ hV ht E).commutant (origin χ hV ht) :=
    (hcy (closure E)ᶜ isClosed_closure.isOpen_compl
      (nonempty_compl.mpr hE.isCompact_closure.ne_univ)).mono
        (hl.apart he (disjoint_compl_left.mono_right subset_closure))
  exact intertwine_of_finite hact hv' (time_unique hm hgen hl hcy hT hv hz)
    (origin_norm χ hV ht) (apart_dual hDE) (apart_dual hCF')
    hδ htr hinfo hgap (hcy D hd hn) hfar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far
end
