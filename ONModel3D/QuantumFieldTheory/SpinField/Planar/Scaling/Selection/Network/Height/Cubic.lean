module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Choice
import Mathlib.Tactic.Linarith

/-! The elimination just above energy three. The band consists of the
magnetic levels up to three, the contraction beats the third power of
the ratio, and the outer templates have small second differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Recovery.Layer.Match.Sphere (unit)
open Equator.Rigid (axialUnit)
open Eliminate (low sampleMesh)
open Eliminate.Origin (Middle)
open Letter.Packet.Field.Radial (System)
open Letter.Packet.Field.Plane (chamber remote)
open Window (readings inner outer inside outside synth Bent)
open ContinuousLinearMap (adjoint)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R : Spacing} {Δ K C D q q' : ℝ}

/-- A faster hidden decay may be read with any smaller power. -/
theorem Hidden.mono {hν : IsFreeBoundaryState betaChi ν} (h : Hidden hν S p Q R K q' D)
    (hK : 0 < K) (hD : 0 ≤ D) (hq : q ≤ q') : Hidden hν S p Q R K q D := by
  intro r hr hl X M hM hx k u hu hk
  obtain ⟨V,V',Y,hs,hY,hf⟩ := h r hr hl X M hM hx k u hu hk
  refine ⟨V,V',Y,hs,hY,hf.mono fun i hi => hi.trans ?_⟩
  have hu' := hK.trans hu
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos hK hu')
    ((div_le_one hu').mpr hu.le) hq) (mul_nonneg hD hM.le)

/-- All magnetic levels up to three are removed at once. The number
delta is chosen from the magnetic and the hidden gap, before all
templates and ratios. -/
theorem cubic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q) (hm : Middle ν S p Q R C)
    (hh : Hidden hν S p Q R (2/R.val) q D) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ low Q Δ (3+10*δ) = low Q Δ 3 ∧
      ∀ {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ (3+10*δ))]
        (e : OrthonormalBasis κ ℝ (low Q Δ (3+10*δ))),
      ∃ (hc : (half R).val ≤ 1) (X : κ → readings (chamber 0 (half R))) (A : ℝ), 0 ≤ A ∧
        (low Q Δ (3+10*δ)).orthogonalProjectionOnto.comp (synth e (inner s hc ∘ X)) = 1 ∧
        ‖synth e (inner s hc ∘ X)‖ ≤ 2 ∧
        ∀ᶠ B : ℕ in atTop, ∃ Y : κ → readings (remote 0 unit),
          let f := synth e (inner s hc ∘ X)
          let g := adjoint (synth e (outer s ∘ Y))
          (∀ i, Bent (Y i).val) ∧ ‖g.comp f - 1‖ ≤ 1/4 ∧ ‖g‖ ≤ 2 ∧
          (B:ℝ)^(3+10*δ) * ‖g - (low Q Δ (3+10*δ)).orthogonalProjectionOnto‖ ≤ 1 ∧
          ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
            Effective e ν A C (3+6*δ) B i
              (fun j => inside hS (axialUnit hν) (sampleMesh R i) i (X j))
              (fun j => outside hS (axialUnit hν) (sampleMesh R i) (Y j)) := by
  obtain ⟨η,hη,hband⟩ := band_eq s 3
  let δ := min (min η (q-3)) (1/20) / 10
  have h₀ : 0 < min (min η (q-3)) (1/20) :=
    lt_min (lt_min hη (sub_pos.mpr hq)) (by norm_num)
  have hδ : 0 < δ := div_pos h₀ (by norm_num)
  have h₁ : 10*δ = min (min η (q-3)) (1/20) := mul_div_cancel₀ _ (by norm_num)
  have h₂ : 10*δ ≤ η := h₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h₃ : 10*δ ≤ q-3 := h₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h₄ : 10*δ ≤ 1/20 := h₁.trans_le (min_le_right _ _)
  have hR₀ : 0 < R.val := R.property
  have hh' := hh.mono (div_pos two_pos hR₀) hD (show 3+10*δ ≤ q by linarith only [h₃])
  refine ⟨δ,hδ,by linarith only [h₄],hband _ (by linarith only [hδ]) (by linarith only [h₂]),?_⟩
  intro κ _ _ e
  have hc : (half R).val ≤ R.val := half_le_self hR₀.le
  have hc' : (half R).val ≤ 1 := hc.trans (hR.le.trans (by norm_num))
  obtain ⟨X,hX,hf,hY⟩ := Window.prepare_smooth s e hc'
  obtain ⟨A,hA,he⟩ := effective e hν hS hp hQ s hR hC hD (by linarith only [hδ])
    (show 3+6*δ < 3+10*δ by linarith only [hδ]) hm hh' hc hc' X
  refine ⟨hc',X,A,hA,hX,hf,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with B hB hB'
  have hpow : 0 < (B:ℝ)^(3+10*δ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hB') _
  obtain ⟨Y,hb,hd,hg,hT⟩ := hY (min (((B:ℝ)^(3+10*δ))⁻¹) (1/8)) (by positivity) (min_le_right _ _)
  have hd' : (B:ℝ)^(3+10*δ) * ‖adjoint (synth e (outer s ∘ Y)) -
      (low Q Δ (3+10*δ)).orthogonalProjectionOnto‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hd.trans (min_le_left _ _)) hpow.le).trans_eq
      (mul_inv_cancel₀ hpow.ne')
  exact ⟨Y,hb,hT,hg,hd',hB Y hT hg hd'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
