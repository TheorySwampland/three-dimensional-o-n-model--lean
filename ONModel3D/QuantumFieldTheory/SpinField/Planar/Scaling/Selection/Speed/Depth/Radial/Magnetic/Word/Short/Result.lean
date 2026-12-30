module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Uniform
import Mathlib.Tactic.Linarith

/-! At every sufficiently large wall ratio choose any fixed
short template unit. On late visits to a neighborhood of the cluster,
the full magnetic erasure still has the strict cubic reserve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Network.Eliminate.Origin (Middle)
open Network.Eliminate.Sample (Exterior)
open Letter.Packet.Field.Radial (System)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R : Spacing} {Δ C D q d b : ℝ}

theorem gain_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : Critical.Interaction.Scales Q Δ) (R τ : Spacing) :
    Tendsto (fun i => gain hν τ Δ (sampleMesh R i)) (neighborhood ν S p Q R)
      (𝓝 (⟨1,one_pos⟩ : Spacing)) := by
  have ha := Eliminate.vanishing R
  have : IsCountablyGenerated (neighborhood ν S p Q R) :=
    probe_visit_countablyGenerated hν hS hp ha Q
  refine tendsto_iff_seq_tendsto.mpr fun r hr => ?_
  obtain ⟨ht,hl⟩ := (tendsto_probe_visit_iff hν hS hp ha).mp hr
  exact tendsto_subtype_rng.mpr (gain_limit hν hS hp (ha.comp ht) hl.1 hs τ)

def inner (hν : IsFreeBoundaryState betaChi ν) {κ : Type} {u v : ℝ}
    (R τ : Spacing) (Δ : ℝ) (c : κ → Label u v →₀ ℝ) (i : ℕ) : κ → Test i :=
  input hν R c i (gain hν τ Δ (sampleMesh R i))

def outer (hν : IsFreeBoundaryState betaChi ν) {κ : Type}
    (R τ : Spacing) (Δ : ℝ) (Y : κ → Exterior →₀ ℝ) (i : ℕ) : κ → Outer :=
  output hν R Δ Y i (gain hν τ Δ (sampleMesh R i))

theorem effective (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 ≤ q) (hb : b < q) (hd : q ≤ d)
    (hm : Middle ν S p Q R C) (hh : Height.Hidden hν S p Q R (2/R.val) q D)
    {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ d)]
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) {u v : ℝ} (hv : v < R.val)
    (c : κ → Label u v →₀ ℝ) (hs : Critical.Interaction.Scales Q Δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : κ → Exterior →₀ ℝ, ∀ τ : Spacing,
      let f := realize e c Q Δ
      let g := (realize e Y Q Δ).adjoint
      ‖g.comp f - 1‖ ≤ 1/4 → ‖g‖ ≤ 2 →
      (B:ℝ)^d * ‖g - (low Q Δ d).orthogonalProjectionOnto‖ ≤ 1 →
      ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
        Height.Effective e ν A C b B i (inner hν R τ Δ c i) (outer hν R τ Δ Y i) := by
  obtain ⟨A,hA,he⟩ := valid hν hS hp hQ s hR hC hD hq hb hd hm hh e hv c
  refine ⟨A,hA,?_⟩
  filter_upwards [he] with B hB Y τ f g h₁ h₂ h₃
  have ht := (tendsto_id.prodMk (gain_tendsto hν hS hp hs R τ)).eventually (hB Y)
  obtain ⟨I,hI,_,⟨U,hU,hj⟩,hc⟩ := mem_inf_iff_superset.mp ht
  exact ⟨U,hU,Eventually.mono hI fun i hi hu => hc ⟨hi,hj hu⟩ h₁ h₂ h₃⟩

theorem cubic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hs : Critical.Interaction.Scales Q Δ)
    (hR : R.val < 1/4096) (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q)
    (hm : Middle ν S p Q R C) (hh : Height.Hidden hν S p Q R (2/R.val) q D) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ low Q Δ (3+10*δ) = low Q Δ 3 ∧
      ∀ {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ 44)]
        (e : OrthonormalBasis κ ℝ (low Q Δ 44))
        (c : κ → Label (R.val/32) (R.val/16) →₀ ℝ),
      ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, (B:ℝ)^(-(3+4*δ)) ≤ Flow.markPrice B ∧
        ∀ Y : κ → Exterior →₀ ℝ, ∀ τ : Spacing,
        let f := realize e c Q Δ
        let g := (realize e Y Q Δ).adjoint
        ‖g.comp f - 1‖ ≤ 1/4 → ‖g‖ ≤ 2 →
        (B:ℝ)^44 * ‖g - (low Q Δ 44).orthogonalProjectionOnto‖ ≤ 1 →
        ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
          Height.Effective e ν A C (3+6*δ) B i (inner hν R τ Δ c i) (outer hν R τ Δ Y i) := by
  obtain ⟨η,hη,hband⟩ := Height.band_eq s 3
  let δ := min (min η (q-3)) (1/20) / 10
  have hδ : 0 < δ := div_pos (lt_min (lt_min hη (sub_pos.mpr hq)) (by norm_num)) (by norm_num)
  have h₀ : 10*δ = min (min η (q-3)) (1/20) := mul_div_cancel₀ _ (by norm_num)
  have h₁ : 10*δ ≤ η := h₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : 10*δ ≤ q-3 := h₀.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : 10*δ ≤ 1/20 := h₀.trans_le (min_le_right _ _)
  have hR₀ : 0 < R.val := R.property
  have hh' := hh.mono (div_pos two_pos hR₀) hD (show 3+10*δ ≤ q by linarith only [h₂])
  refine ⟨δ,hδ,by linarith only [h₃],hband _ (by linarith only [hδ]) (by linarith only [h₁]),?_⟩
  intro κ _ _ e c
  obtain ⟨A,hA,he⟩ := effective hν hS hp hQ s hR hC hD (by linarith only [hδ])
    (show 3+6*δ < 3+10*δ by linarith only [hδ]) (by linarith only [h₃]) hm hh' e
    (show R.val/16 < R.val by linarith only [hR₀]) c hs
  refine ⟨A,hA,?_⟩
  filter_upwards [Flow.markPrice_decay hδ,he] with B hB h'
  simp only [Real.rpow_ofNat] at h'
  exact ⟨hB,h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
