module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Origin

/-! A shrinking detector suffices for the mass contradiction. The
starting law is chosen among radii admitting the actual thermal test.
No common spectral width or overlap bound is imposed on the cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

open Infrared (Dipole Row)
open Infrared.Correlation (interior outer budget geometry)
open Infrared.Continuity (Detects)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {u : ℕ → ℕ} {P : FieldLaw 2} {η D γ : ℝ} {M : ℝ → ℝ → ℝ}

theorem conflict (hS : IsRawField S) (ho : Orbit P (profile P) η) (h : Laws S P η)
    (hγ : 0 < γ) (hD : 1 ≤ D) (hw : Infrared.WallBound M D)
    (hc : ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      0 ≤ Infrared.covariance P (profile P) interior outer r s ∧
      Infrared.covariance P (profile P) interior outer r s ≤ D * M r s ∧ M r (2*s) ≤ D * M r s)
    (hp : ∀ Y ∈ Infrared.cluster P (profile P),
      Detects P (profile P) M interior outer Y (energy Y) (energy Y + γ))
    (hf : ∃ᶠ r in atTop, Heat.Source ν 1 u P (profile P) interior outer r) : False := by
  have hs (Y) (hY : Y ∈ Infrared.cluster P (profile P)) : ∃ Δ, Scales Y Δ :=
    ⟨_,h.scales hY⟩
  have hx := ho.extracts hs
  have hG := ho.strict.positive
  have hb := Infrared.Correlation.budget_pos Infrared.Correlation.windows
  have hE := Infrared.Continuity.continuous ho hs hb.le (h.radial hS ho)
    (zero_lt_one.trans_le hD) hw (fun r hr s hs =>
      ⟨(hc r hr s hs).1,(hc r hr s hs).2.1⟩)
    (fun Y hY => ⟨_,le_add_of_nonneg_right hγ.le,hp Y hY⟩)
  have he (Y) (hY : Y ∈ Infrared.cluster P (profile P)) : energy Y ≤ 11/4 := by
    have hh := (lt_min_iff.mp (h.endpoint hS hY).1).2
    linarith only [hh]
  obtain ⟨d,hd,hcompact,hd'⟩ := hx.choose hG hE he
  have hproj : Infrared.Projection P (profile P) d M interior outer γ := by
    intro r T z Y Δ e hl
    have hY : Y ∈ Infrared.cluster P (profile P) := ⟨T,hl.large,hl.field.1⟩
    rw [hd' _ _ _ _ hl]
    exact hp Y hY r T z hl.large hl.field
  have hcmp := Infrared.Comparison.of_wall hγ.le (fun s _ => hd s) hD hc
  obtain ⟨s,hs',hsource⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨φ,Y,Δ,e,_,hl⟩ := hcompact s hs'
  have hY : Y ∈ Infrared.cluster P (profile P) := ⟨s ∘ φ,hl.large,hl.field.1⟩
  obtain rfl := hd' _ _ _ _ hl
  have hΔ := hl.scales hx
  obtain ⟨α,hα,a,ha,hr⟩ := h.radial hS ho Y hY Δ hΔ
  have hu := Infrared.Continuity.envelope ho hx hl.large hl.field hΔ hr hα hw
    (le_add_of_nonneg_right hγ.le) (hp Y hY)
  obtain ⟨k,_,hk⟩ := Infrared.Origin.lower hG hγ (fun s _ => hd s) hcmp (hproj.moving hcompact)
    hu hw hl hα ha hr
  obtain ⟨i,hi,c,hc',hlo⟩ := ((hl.large.eventually_gt_atTop 0).and hk).exists
  have hA : Heat.Separated outer :=
    ⟨geometry.outer.1.1,geometry.outer.2.1,geometry.apart_outer⟩
  let R := (2:ℝ)^k * (s ∘ φ) i
  have hR : 0 < R := mul_pos (by positivity) hi
  obtain ⟨C,_,hhi⟩ := (hsource (φ i)).dyadic ho.strict.relative hA hi hR
  exact incompatible_dyadic (cov := fun j =>
    Infrared.covariance P (profile P) interior outer (s (φ i)) (2^j * R))
    hR hc' ((Eventually.of_forall hlo).and hhi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Probe
end
