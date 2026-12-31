module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low.Detection

/-! A square map of the tested columns is nonsingular on the smaller band. Its surjectivity and the larger-band detection give the exact gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low

open Filter
open Network.Flow.Cut (probe synth synth_apply expansion expansion_apply weighted)
open scoped Topology RealInnerProductSpace

open Critical Stress Network.Flow
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Network.Eliminate (low)
open Stress.Insertion.Radial (Band UnitRadius flow band_lower band_invariant band_mono)
open Stress.Multiple.Expansion (modes orthogonal_decay)

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p q B a b d D M : ℝ} {m : ℕ}

variable {x : Fin m → Cut.Combination} {w : Fin m → ℝ}

namespace Evidence

theorem surjective (h : Evidence K Δ B p b M x w) (s : Data Q K Δ) (hB : 1 < B)
    (hb : b < (B⁻¹)^q) (hp : 0 ≤ p) (hpq : p ≤ q) :
    Function.Surjective (observe K Δ p x) := by
  have hi := h.injective s hB hb hpq
  let V := layer K Δ p
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_injective _ hi
  let L := V.orthogonalProjectionOnto.comp (synth (labels K Δ ∘ x))
  let A := (observe K Δ p x).comp L.toLinearMap
  have ha : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    have hl : L z = 0 := hi (hz.trans (map_zero _).symm)
    by_contra he
    apply h.lower_bound s hB hp z he
    have hm := V.sub_starProjection_mem_orthogonal (synth (labels K Δ ∘ x) z)
    have hz' : V.starProjection (synth (labels K Δ ∘ x) z) = 0 :=
      congrArg Subtype.val hl
    rwa [hz',sub_zero] at hm
  intro z
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp ha z
  exact ⟨L y,hy⟩

theorem gap (h : Evidence K Δ B p b M x w) (s : Data Q K Δ) (hB : 1 < B)
    (hb : b < (B⁻¹)^q) (hp : 0 ≤ p) (hpq : p ≤ q) :
    layer K Δ q = layer K Δ p := by
  refine le_antisymm ?_ (band_mono hpq)
  intro y hy
  obtain ⟨z,hz⟩ := h.surjective s hB hb hp hpq (probe (labels K Δ ∘ x) y)
  have he : (⟨z.val,band_mono hpq z.property⟩ : layer K Δ q) = ⟨y,hy⟩ :=
    h.injective s hB hb (le_refl q) hz
  have he' : z.val = y := congrArg Subtype.val he
  rw [← he']
  exact z.property

end Evidence

structure Chart (K : Kernel 2) (Δ p : ℝ) (m : ℕ) (C : ℝ) where
  read : layer K Δ p ≃ₗ[ℝ] (Fin m → ℝ)
  forward : ∀ y, ‖read y‖ ≤ C * ‖y‖
  backward : ∀ z, ‖read.symm z‖ ≤ C * ‖z‖

theorem Evidence.chart (h : Evidence K Δ B p b M x w) (s : Data Q K Δ) (hB : 1 < B)
    (hb : b < (B⁻¹)^q) (hp : 0 ≤ p) (hpq : p ≤ q) :
    Nonempty (Chart K Δ p m (max M (M / ((B⁻¹)^q-b)))) := by
  let L := LinearEquiv.ofBijective (observe K Δ p x)
    ⟨h.injective s hB hb hpq,h.surjective s hB hb hp hpq⟩
  refine ⟨⟨L,fun y => ?_,fun z => ?_⟩⟩
  · exact (probe (labels K Δ ∘ x)).le_of_opNorm_le (h.analysis.trans (le_max_left _ _)) y.val
  have ht := h.detect s hB hb (L.symm z).val (band_mono hpq (L.symm z).property)
  change ‖L.symm z‖ ≤ _ * ‖L (L.symm z)‖ at ht
  rw [L.apply_symm_apply] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable {I : Type*} {l : Filter I} [l.NeBot] {k : I → Kernel 2} {δ : I → ℝ}

theorem chart {P : I → FieldLaw 2} (s : Spectrum Q Δ) (ha : Arbitrary l k δ Q Δ)
    (hd : d < p) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < D)
    (hD : 2 ≤ D) (he : low Q Δ D = low Q Δ d) :
    ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∀ _ : Data (P i) (k i) (δ i),
      layer (k i) (δ i) q = layer (k i) (δ i) p ∧
        Nonempty (Chart (k i) (δ i) p (dim Q Δ d) C) := by
  obtain ⟨B,hB,b,_,hb,M,hM,x,w,hu⟩ := transfer s ha hd hq hD he
  refine ⟨_,hM.trans (le_max_left _ (M / ((B⁻¹)^q-b))),?_⟩
  filter_upwards [hu] with i hi v
  exact ⟨hi.gap v hB hb hp hpq,hi.chart v hB hb hp hpq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low
end
