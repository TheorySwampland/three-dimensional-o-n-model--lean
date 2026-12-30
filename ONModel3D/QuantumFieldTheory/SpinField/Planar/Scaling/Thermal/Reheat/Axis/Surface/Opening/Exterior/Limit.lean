module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Selection

/-! Complete the weak localization argument on every subsequence
by pushing a free ultrafilter forward along that subsequence.
All six collar regions have the required margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Planar.Recovery Planar.Recovery.Plane
open Planar.Recovery.Plane.Transport
open Planar.Recovery.Plane.Hole.Reduce (view radius)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hQ : Reheat.Realization S b a z μ)
    (hface : Opening.Transports ρ b μ π G (fun _ => face) zeroRecord)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

open Planar.Recovery.Plane.Contact (collarRegion collarRegion_buffer collarRegion_open)

def BufferedLimit (D E : Set ℂ) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ (C : ℝ), 0 < C →
      ∀ (W : ℕ → SpinConfiguration 2 → ℝ), (∀ n, Measurable[Contact.sampledInformation (a (k n)) D] (W n)) → (∀ n σ, |W n σ| ≤ C) →
        ∀ (f : ℕ → Lp ℝ 2 ρ), (∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n)) →
        ∀ y, (∀ x : Lp ℝ 2 μ.toMeasure,
          Tendsto (fun n => ⟪embed r.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) →
            y ∈ closure (Opening.inside r E)

section

variable (D : Set ℂ)

theorem subsequence_observation (k : ℕ → ℕ) (hk : StrictMono k) (C : ℝ) (hC : 0 < C)
    (W : ℕ → SpinConfiguration 2 → ℝ)
    (hW : ∀ n, Measurable[Contact.sampledInformation (a (k n)) D] (W n))
    (hb : ∀ n σ, |W n σ| ≤ C)
    (f : ℕ → Lp ℝ 2 ρ) (hf : ∀ n, ⇑(f n) =ᵐ[ρ] W n ∘ π (k n))
    (y : Lp ℝ 2 μ.toMeasure)
    (hw : ∀ x : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun n => ⟪embed r.field x,f n⟫) atTop (𝓝 ⟪x,y⟫)) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      y ∈ observations r U (fun i => Footprint.Exterior.Grid.sites (a i) D) := by
  let U₀ : Ultrafilter ℕ := Ultrafilter.of atTop
  let U := U₀.map k
  let g := Function.extend k f (fun _ => (0 : Lp ℝ 2 ρ))
  have hu₀ : (U₀ : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : (U : Filter ℕ) ≤ atTop :=
    (Filter.map_mono hu₀).trans hk.tendsto_atTop
  have hg (n : ℕ) : g (k n) = f n := hk.injective.extend_apply f _ n
  have hnorm (n : ℕ) : ‖f n‖ ≤ C := by
    have hb' : ∀ᵐ ξ ∂ρ, ‖f n ξ‖ ≤ C := (hf n).mono fun ξ hξ => by
      rw [hξ,Real.norm_eq_abs]
      exact hb n (π (k n) ξ)
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hC.le hb'
  have hmem (n : ℕ) : f n ∈ Hole.Reduce.view (r.mesh (k n)) (Footprint.Exterior.Grid.sites (a (k n)) D) := by
    have hm : Measurable[Cell.information (Footprint.Exterior.Grid.sites (a (k n)) D)] (W n) := hW n
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_,(hm.comp (comap_measurable (π (k n)))).stronglyMeasurable,hf n⟩
  refine ⟨U,hu,g,C,?_,?_,?_⟩
  · exact eventually_map.mpr (.of_forall fun n => by simpa only [hg] using hnorm n)
  · exact eventually_map.mpr (.of_forall fun n => by simpa only [hg] using hmem n)
  · intro x
    change Filter.map (fun i => ⟪embed r.field x,g i⟫) (Filter.map k (U₀ : Filter ℕ)) ≤ 𝓝 ⟪x,y⟫
    rw [Filter.map_map]
    exact ((hw x).mono_left hu₀).congr fun n => by simp only [Function.comp_apply,hg]

end

variable (hc : Guard.Corner) (hsl : Guard.Slit)
include hS hQ hface hc hsl

/-- Exterior localization for arbitrary exact planar readings on any
strictly increasing sequence. The margin is permitted to be arbitrarily small. -/
theorem limit {D E : Set ℂ} {e : ℝ}
    (he : 0 < e) (hE : IsOpen E) (h : Metric.thickening e D ⊆ E) :
    BufferedLimit r D E := by
  intro k hk C hC W hW hb f hf y hw
  obtain ⟨U,hu,hy⟩ := subsequence_observation r D k hk C hC W hW hb f hf y hw
  exact buffered r hS hQ hface hu hc hsl he hE h hy

/-- All six collar records have the outer weak-limit property. -/
theorem collar (P Q : Finset ℂ) {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∀ i : Fin 6, ∀ u > t, ∃ v ∈ Set.Ioo t u,
      BufferedLimit r (collarRegion P Q p q i v) (collarRegion P Q p q i u) := by
  intro i u hu
  obtain ⟨v,hv,hvu⟩ := exists_between hu
  obtain ⟨e,he,hs⟩ := collarRegion_buffer P Q hp hq hvu
  exact ⟨v,⟨hv,hvu⟩,limit r hS hQ hface hc hsl he (collarRegion_open P Q p q i u) (hs i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior
end
