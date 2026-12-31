module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Current
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Extend a matrix-element formula from a dense family of vectors
to all smooth vectors by testing first in time. Only the smeared
commutator has to depend continuously on the outer vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

open MeasureTheory Trace
open scoped ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

variable [CompleteSpace H]
variable (g : Germ R p (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock (time R) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z v : H}

variable {N : VonNeumannAlgebra H} {X : H →L[ℂ] H}
local notation "Φ" => g.heated hR hT

variable {q : ℝ} {Z : Set H} {F : ℝ → H}

theorem extend_test (hZ : Dense Z) (hF : Continuous F) {x : ℝ}
    {w : H → ℝ → ℂ} (hw : ∀ v ∈ orbit (time R), Continuous (w v))
    (hs : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ V : H, ∀ v ∈ orbit (time R), (∫ t, f t • w v t) = ⟪v,V⟫_ℂ)
    (h₀ : Z ⊆ orbit (time R))
    (he : ∀ᶠ t in 𝓝 x, ∀ v ∈ Z, w v t = ⟪v,F t⟫_ℂ)
    (hz : z ∈ orbit (time R)) : w z =ᶠ[𝓝 x] fun t => ⟪z,F t⟫_ℂ := by
  obtain ⟨D,hD,ho,hx⟩ := mem_nhds_iff.mp he
  let L : ℝ → ℂ := fun t => w z t - ⟪z,F t⟫_ℂ
  have hl : Continuous L := (hw z hz).sub (continuous_const.inner hF)
  suffices hh : L =ᵐ[volume.restrict D] fun _ => 0 by
    filter_upwards [ho.mem_nhds hx] with t ht
    exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hh ho hl.continuousOn continuousOn_const ht)
  rw [Filter.EventuallyEq,ae_restrict_iff' ho.measurableSet]
  refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hl.continuousOn.locallyIntegrableOn ho.measurableSet) ?_
  intro f hf hf' hfd
  obtain ⟨V,hV⟩ := hs f hf hf'
  have hi : Integrable (fun t => f t • F t) :=
    (hf.continuous.smul hF).integrable_of_hasCompactSupport hf'.smul_right
  have hint (u : H) : ⟪u,∫ t, f t • F t⟫_ℂ = ∫ t, f t • ⟪u,F t⟫_ℂ := by
    change innerSL ℂ u (∫ t, f t • F t) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    exact integral_congr_ae (.of_forall fun t => (innerSL ℂ u).map_smul_of_tower (f t) (F t))
  have hh : ∀ u : H, ⟪u,V⟫_ℂ = ⟪u,∫ t, f t • F t⟫_ℂ := by
    intro u
    refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) (hZ u)
    intro v hv
    change ⟪v,V⟫_ℂ = ⟪v,∫ t, f t • F t⟫_ℂ
    rw [← hV v (h₀ hv),hint]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    by_cases ht : f t = 0
    · rw [ht,zero_smul,zero_smul]
    rw [hD (hfd (subset_tsupport f ht)) v hv]
  have hi₁ : Integrable fun t => f t • w z t :=
    (hf.continuous.smul (hw z hz)).integrable_of_hasCompactSupport hf'.smul_right
  have hi₂ : Integrable fun t => f t • ⟪z,F t⟫_ℂ :=
    (hf.continuous.smul (continuous_const.inner hF)).integrable_of_hasCompactSupport hf'.smul_right
  simp only [L,smul_sub]
  rw [integral_sub hi₁ hi₂,hV z hz,hh,hint,sub_self]

include hR hT hc hsym in
theorem extend (hX : X ∈ smooth (time R) N) (hv : v ∈ orbit (time R))
    (hZ : Dense Z) (h₀ : Z ⊆ orbit (time R)) (hF : Continuous F) (hq : 0 < q)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ Z, Scale.mass q (current g u X v) t = ⟪u,F t⟫_ℂ)
    (hz : z ∈ orbit (time R)) :
    Scale.mass q (current g z X v) =ᶠ[𝓝 (0:ℝ)] fun t => ⟪z,F t⟫_ℂ := by
  have hw (u : H) (hu : u ∈ orbit (time R)) := continuous_current g hR hT hc hsym hu hv hX
  refine extend_test (w := fun u => Scale.mass q (current g u X v)) hZ hF
    (fun u hu => Scale.continuous_mass hq (hw u hu)) ?_ h₀ he hz
  intro f hf hf'
  obtain ⟨h,hh⟩ := Scale.weighted hq hf hf'
  refine ⟨(Φ).field hc h ⟨X v,smooth_orbit hX hv⟩ - X ((Φ).field hc h ⟨v,hv⟩),fun u hu => ?_⟩
  rw [hh _ (hw u hu),tested g hR hT hc hsym hu hv hX h,
    ContinuousLinearMap.adjoint_inner_left,inner_sub_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Plate
end
