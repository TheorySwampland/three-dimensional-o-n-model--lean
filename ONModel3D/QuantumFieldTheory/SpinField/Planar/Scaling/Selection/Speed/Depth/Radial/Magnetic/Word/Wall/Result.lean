module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Reserve
import Mathlib.Tactic.Linarith

/-! Eliminate a fixed collection of point templates at every late
wall near the cluster law. A single choice of the ratio leaves room for
the graph weight and for the decay of the physical remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Eliminate (low step)
open Network.Eliminate.Wall (Test Outer row)
open scoped Topology Ring
open Network.Eliminate (Label sampleMesh vanishing radius_limit realize)
open Network.Eliminate.Origin (Middle)
open Network.Eliminate.Sample (Exterior)
open Network.Eliminate
open Letter.Packet.Field.Radial (System)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R : Spacing} {Δ C D q d b : ℝ}

/-- The upper radius of the inner words only needs to lie strictly
inside the input wall. The rows may be chosen after the ratio. -/
theorem effective (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 ≤ q) (hb : b < q) (hd : q ≤ d)
    (hm : Middle ν S p Q R C) (hh : Height.Hidden hν S p Q R (2/R.val) q D)
    {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ d)]
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) {u v : ℝ} (hv : v < R.val)
    (c : κ → Label u v →₀ ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : κ → Exterior →₀ ℝ,
      let f := realize e c Q Δ
      let g := (realize e Y Q Δ).adjoint
      ‖g.comp f - 1‖ ≤ 1/4 → ‖g‖ ≤ 2 →
      (B:ℝ)^d * ‖g - (low Q Δ d).orthogonalProjectionOnto‖ ≤ 1 →
      ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
        Height.Effective e ν A C b B i
          (fun j => Sample.inner hν (sampleMesh R i) i (c j))
          (fun j => Sample.outer hν (sampleMesh R i) Δ (Y j)) := by
  obtain ⟨A,hA,hprice⟩ := Sample.price hν hS hp hQ R.property hv c
  refine ⟨A,hA,?_⟩
  have hK : 0 < 2/R.val := div_pos two_pos R.property
  filter_upwards [visit e s hν hS hp (vanishing R) hK hq hb hd hC hD hA
    (fun i j => Sample.inner hν (sampleMesh R i) i (c j))
    (fun r hr hl => hprice ((vanishing R).comp hr) hl ((radius_limit R).comp hr))]
    with B hB Y f g hT hg hδ
  exact hB (fun i j => Sample.outer hν (sampleMesh R i) Δ (Y j)) g (g.comp f)
    hT hg hδ fun r hr hl => ⟨Sample.channel_limit hν hS hp ((vanishing R).comp hr) hl s
      ((radius_limit R).comp hr) hv e c Y,relay hν hS hp hQ s hR hC hm hh e Y hr hl⟩

theorem cubic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q)
    (hm : Middle ν S p Q R C) (hh : Height.Hidden hν S p Q R (2/R.val) q D) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ low Q Δ (3+10*δ) = low Q Δ 3 ∧
      ∀ {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ 44)]
        (e : OrthonormalBasis κ ℝ (low Q Δ 44))
        (c : κ → Label (R.val/32) (R.val/16) →₀ ℝ),
      ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, (B:ℝ)^(-(3+4*δ)) ≤ Flow.markPrice B ∧
        ∀ Y : κ → Exterior →₀ ℝ,
        let f := realize e c Q Δ
        let g := (realize e Y Q Δ).adjoint
        ‖g.comp f - 1‖ ≤ 1/4 → ‖g‖ ≤ 2 →
        (B:ℝ)^44 * ‖g - (low Q Δ 44).orthogonalProjectionOnto‖ ≤ 1 →
        ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
          Height.Effective e ν A C (3+6*δ) B i
            (fun j => Sample.inner hν (sampleMesh R i) i (c j))
            (fun j => Sample.outer hν (sampleMesh R i) Δ (Y j)) := by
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
  obtain ⟨A,hA,h⟩ := effective hν hS hp hQ s hR hC hD (by linarith only [hδ])
    (show 3+6*δ < 3+10*δ by linarith only [hδ]) (by linarith only [h₃]) hm hh' e
    (show R.val/16 < R.val by linarith only [hR₀]) c
  refine ⟨A,hA,?_⟩
  filter_upwards [Flow.markPrice_decay hδ,h] with B hB h'
  simp only [Real.rpow_ofNat] at h'
  exact ⟨hB,h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
