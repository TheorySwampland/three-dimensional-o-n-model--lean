module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Reference
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume

/-! The free angular reference, os/vector/bridge.md, lines 21–34 and 61.
The couplings vanish on crossing bonds, so only the radii inside the
region enter the density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record)

variable {N : ℕ+} {D : Finset Site} {ρ τ : Site → ℝ}

def freeEdge (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (e : ↥(incidentBonds D)) : ℝ :=
  XY.freeCoupling β D D e * ρ e.val.1 * ρ (target e.val)

def freeWeight (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (z : ↥D → Circle) : ℝ :=
  XY.angleWeight (XY.bondCharge D) (freeEdge β D ρ) 1 z

theorem continuous_freeEdge (β : ℝ) (D : Finset Site) : Continuous (freeEdge β D) :=
  continuous_pi fun e =>
    (continuous_const.mul (continuous_apply e.val.1)).mul (continuous_apply (target e.val))

private theorem continuous_edgeWeight (D : Finset Site) :
    Continuous (fun p : (↥(incidentBonds D) → ℝ) × (↥D → Circle) =>
      XY.angleWeight (XY.bondCharge D) p.1 1 p.2) :=
  (continuous_finsetSum _ fun e _ =>
    ((continuous_apply e).comp continuous_fst).mul
      ((XY.realTest (XY.bondCharge D e) 1).continuous.comp continuous_snd)).rexp

theorem continuous_freeWeight (β : ℝ) (D : Finset Site) :
    Continuous (fun p : (Site → ℝ) × (↥D → Circle) => freeWeight β D p.1 p.2) :=
  (continuous_edgeWeight D).comp
    (((continuous_freeEdge β D).comp continuous_fst).prodMk continuous_snd)

theorem freeWeight_pos (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (z : ↥D → Circle) :
    0 < freeWeight β D ρ z := Real.exp_pos _

theorem continuous_freePartition (β : ℝ) (D : Finset Site) :
    Continuous (fun ρ => XY.partition (XY.bondCharge D) (freeEdge β D ρ) 1) := by
  suffices hc : Continuous (fun A => XY.partition (XY.bondCharge D) A 1) from
    hc.comp (continuous_freeEdge β D)
  simpa only [Measure.restrict_univ, XY.partition] using
    continuous_parametric_integral_of_continuous (μ := XY.product (↥D))
      (f := fun A z => XY.angleWeight (XY.bondCharge D) A 1 z)
      (continuous_edgeWeight D) isCompact_univ

theorem freeEdge_congr (β : ℝ) (he : ∀ x ∈ D, ρ x = τ x) :
    freeEdge β D ρ = freeEdge β D τ := by
  funext e
  by_cases h : e.val.1 ∈ D ∧ target e.val ∈ D
  · rw [freeEdge, freeEdge, he _ h.1, he _ h.2]
  · simp [freeEdge, XY.freeCoupling, h]

theorem freeWeight_congr (β : ℝ) (he : ∀ x ∈ D, ρ x = τ x) :
    freeWeight β D ρ = freeWeight β D τ := by
  unfold freeWeight
  rw [freeEdge_congr β he]

def freeAngles (i j : Fin N) (β : ℝ) (D : Finset Site) : AngleLaw i j D where
  density U := ⟨fun z => freeWeight β D (Amplitude.length U) z /
    XY.partition (XY.bondCharge D) (freeEdge β D (Amplitude.length U)) 1,
    ((continuous_freeWeight β D).comp (continuous_const.prodMk continuous_id)).div_const _⟩
  continuous := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hc := (Amplitude.continuous_length i j).comp
      (continuous_fst (X := Record i j) (Y := ↥D → Circle))
    exact ((continuous_freeWeight β D).comp (hc.prodMk continuous_snd)).div
      ((continuous_freePartition β D).comp hc) (fun _ => (XY.partition_pos _ _ _).ne')
  pos U z := div_pos (freeWeight_pos β D _ z) (XY.partition_pos _ _ _)
  one U := by
    change (∫ z, freeWeight β D (Amplitude.length U) z /
      XY.partition (XY.bondCharge D) (freeEdge β D (Amplitude.length U)) 1
      ∂XY.product (↥D)) = 1
    rw [integral_div]
    exact div_self (XY.partition_pos _ _ _).ne'

theorem freeAngles_density (i j : Fin N) (β : ℝ) (D : Finset Site)
    (U : Record i j) (z : ↥D → Circle) :
    (freeAngles i j β D).density U z = freeWeight β D (Amplitude.length U) z /
      XY.partition (XY.bondCharge D) (freeEdge β D (Amplitude.length U)) 1 := rfl

theorem freeAngles_congr {i j : Fin N} (β : ℝ) {U V : Record i j}
    (he : ∀ x ∈ D, Amplitude.length U x = Amplitude.length V x) :
    (freeAngles i j β D).density U = (freeAngles i j β D).density V := by
  ext z
  rw [freeAngles_density, freeAngles_density, freeWeight_congr β he, freeEdge_congr β he]

theorem integral_freeAngles (i j : Fin N) (β : ℝ) (D : Finset Site)
    (U : Record i j) (F : (↥D → Circle) → ℝ) :
    (∫ z, F z * (freeAngles i j β D).density U z ∂XY.product (↥D)) =
      XY.angleAverage (XY.bondCharge D) (freeEdge β D (Amplitude.length U)) 1 F := by
  simp only [freeAngles_density, freeWeight, ← mul_div_assoc, integral_div, XY.angleAverage]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
end
