module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Moment
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Frame

/-! The quotient of two lattice readings equals the remote functional
on a single centered predictor. Both magnetic factors cancel, and the
remote observable retains its original normalization. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open MeasureTheory PhaseDiagram Synchronous Determinant Direction
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose (arm)
open scoped ENNReal

variable {β C δ : ℝ} {D Λ T : Finset Site} {u v : Site} {n : ℕ} {F : Frame} {x z : Point}

theorem magnetic (hβ : 0 ≤ β) (F : Frame) (x z : Point) :
    F.m β x z = (F.a ^ 2)⁻¹ * spinTwoPoint (XY.freeState β) (F.site z - F.site x) := by
  rw [Frame.m, Frame.W, map_smul, smul_eq_mul, dipole_value hβ]

theorem ratio_eq (hβ : 0 ≤ β) (ha : F.a ^ 2 ≠ 0)
    (hY : DependsOn F.Y (D : Set Site)ᶜ)
    (hg : 0 < spinTwoPoint (XY.freeState β) (F.site z - F.site x)) :
    F.l β x z / F.m β x z = F.ell β (fluctuation β D (F.site x) (F.site z)) := by
  have he (X : Reading) : E (XY.freeState β) (predict β D X) = E (XY.freeState β) X := by
    simpa only [mul_one] using
      predict_mul β X (A := D) (V := 1) (by intro σ τ _; rfl)
  rw [magnetic hβ]
  simp only [Frame.l, Frame.W, Frame.ell, fluctuation, cov, sub_mul, smul_mul_assoc,
    one_mul, map_smul, map_sub, E_one, smul_eq_mul, predict_mul β _ hY, he,
    dipole_value hβ, div_eq_mul_inv, mul_inv_rev, inv_inv]
  have ha_nonzero : F.a ≠ 0 := by simpa using ha
  field_simp
  ring

theorem fluctuation_depends (β : ℝ) (ht : neighborhood D ⊆ T) (hu : u ∈ D) (hv : v ∈ D) :
    DependsOn (fluctuation β D u v) (T : Set Site) := by
  have hs := (subset_neighborhood D).trans ht
  have hd : DependsOn (dipole (u,v)) (T : Set Site) := by
    intro σ τ h
    simp only [dipole_apply, h _ (hs hu), h _ (hs hv)]
  intro σ τ h
  simp only [fluctuation, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    predict_depends (β := β) hd ht h]

theorem ratio_le (hβ : 0 ≤ β) (ha : F.a ^ 2 ≠ 0) (hY : DependsOn F.Y (D : Set Site)ᶜ)
    (ht : neighborhood D ⊆ T) (hΛ : T ⊆ Λ) (hu : F.site x ∈ D) (hv : F.site z ∈ D)
    (hg : 0 < spinTwoPoint (XY.freeState β) (F.site z - F.site x))
    (hn : 0 < n) (hc : 0 ≤ C) (hp : 0 ≤ δ) (hδ : δ ≤ 1)
    (ha' : arm β D (F.site x) * arm β D (F.site z) ≤
      δ * spinTwoPoint (XY.freeState β) (F.site z - F.site x))
    (hremote : ∀ V : Reading, DependsOn V (T : Set Site) →
      |F.ell β V| ≤ C * (eLpNorm V (n : ℝ≥0∞) (XY.freeLaw β Λ).toMeasure).toReal) :
    |F.l β x z / F.m β x z| ≤ C * (3 ^ n * δ)^((n:ℝ)⁻¹) := by
  rw [ratio_eq hβ ha hY hg]
  exact (hremote _ (fluctuation_depends β ht hu hv)).trans (mul_le_mul_of_nonneg_left
    (fluctuation_norm hβ (ht.trans hΛ) hu hv hg hn hp hδ ha') hc)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
