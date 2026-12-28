module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Cut

/-! Finite stationary contact from the fixed-position limits, a
depth comparison on actual samples and the leg calibration on the
limiting law. The strong table weight is used only at the last step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Module Meet Meet.Weight BoundedContinuousFunction
open scoped Topology

variable {ι : Type} [Fintype ι] {σ X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {l : Filter σ} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {M : ℕ → ℕ → Sample ι σ V} {B : σ → ℕ}
  {Z : X → W} {L : W →L[ℝ] V} {cut : ℕ → V →L[ℝ] V}

def Calibrates (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℂ)
    (M : ℕ → ℕ → Sample ι σ V) (Z : X → W) (L : W →L[ℝ] V)
    (cut : ℕ → V →L[ℝ] V) : Prop :=
  ∀ c : ℝ → X, ∀ v, HasFPowerSeriesAt c v 0 → c 0 = 0 →
    ∀ a : Terminal.Arc ι, IsLocalHom a → Fixed.Represents a (Fixed.chart b v) →
    ∀ t, Expands (Z ∘ c) t → ∀ k,
      (∀ i, ∀ d ≤ k, PowerSeries.coeff d (a (F i)) = 0) →
      ∀ A, Calibrated k (fun j => (M A j).read a (M A j).laws k) (cut A (L (t k)))

theorem Calibrates.recovery [CompleteSpace V] (h : Calibrates b F M Z L cut) :
    Recovery b F M Z L cut :=
  fun c v hc hc₀ a ha hv t ht k hk A => (h c v hc hc₀ a ha hv t ht k hk A).limit

variable {Ω R : Type*} [TopologicalSpace Ω] [DiscreteTopology Ω]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] {Λ : Ω → ℝ} {δ : ℝ}

theorem weighted_stationary [l.IsCountablyGenerated]
    {M : ℕ → ℕ → Sample ι σ (Ω →ᵇ R)} {Z : X → Ω →ᵇ R}
    {raw : σ → FormalMultilinearSeries ℝ X (Ω →ᵇ R)}
    (hΛ : ∀ x, 0 ≤ Λ x) (hδ : 0 < δ)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (hraw : BoundedCoeff l raw) (hbudget : Tendsto B l atTop)
    (hobs : ∀ A j, (M A j).Observed l F j)
    (ht : Tracking l b M B raw (relax R Λ hΛ δ hδ.le) (fun n => (table R Λ hΛ).mask n))
    (hr : Calibrates b F M Z (relax R Λ hΛ δ hδ.le) (fun n => (table R Λ hΛ).mask n)) :
    Fixed.Stationary l b F (relax R Λ hΛ δ hδ.le ∘ Z)
      (fun s => (relax R Λ hΛ δ hδ.le).compFormalMultilinearSeries (raw s)) :=
  stationary (flat hz hd) hZ hraw hbudget (relax_limit R hΛ hδ) hobs ht hr.recovery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
