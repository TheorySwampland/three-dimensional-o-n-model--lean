module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Stationary

/-! The raw table on a finite stationary arc. First freeze the
complexity and the depth. This gives a finite sample. The reverse
step then acts as the identity through the requested degree. The two
cutoffs are removed in the order depth, then complexity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Asymptotics Module Meet Restriction
open scoped Topology

variable {ι : Type} [Fintype ι] {σ X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {l : Filter σ} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {M : ℕ → ℕ → Sample ι σ V} {B : σ → ℕ}
  {Z : X → W} {raw : σ → FormalMultilinearSeries ℝ X W}
  {L : W →L[ℝ] V} {cut : ℕ → V →L[ℝ] V}

/-- At any bounded graph complexity compare the actual extraction
to the same extraction at a depth negligible relative to the available
budget. The comparison is a statement about the actual side alone. -/
def Tracking (l : Filter σ) (b : Basis ι ℝ X) (M : ℕ → ℕ → Sample ι σ V) (B : σ → ℕ)
    (raw : σ → FormalMultilinearSeries ℝ X W) (L : W →L[ℝ] V)
    (cut : ℕ → V →L[ℝ] V) : Prop :=
  ∀ v : FormalMultilinearSeries ℝ ℝ X, v 0 = 0 →
    ∀ a : Terminal.Arc ι, IsLocalHom a → Fixed.Represents a (Fixed.chart b v) →
    ∀ k A, ∀ τ : ℕ → σ, Tendsto τ atTop l →
      (fun j : ℕ => (j:ℝ)) =o[atTop] (fun j => (B (τ j) : ℝ)) →
      Tendsto (fun j => cut A (L (pull raw (fun _ => v) (τ j) k)) -
        (M A j).read a ((M A j).actual (τ j)) k) atTop (𝓝 0)

/-- Only limiting stationary observations enter at the last stage.
No actual sample occurs in this condition. -/
def Recovery (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℂ)
    (M : ℕ → ℕ → Sample ι σ V) (Z : X → W) (L : W →L[ℝ] V)
    (cut : ℕ → V →L[ℝ] V) : Prop :=
  ∀ c : ℝ → X, ∀ v, HasFPowerSeriesAt c v 0 → c 0 = 0 →
    ∀ a : Terminal.Arc ι, IsLocalHom a → Fixed.Represents a (Fixed.chart b v) →
    ∀ t, Expands (Z ∘ c) t → ∀ k,
      (∀ i, ∀ d ≤ k, PowerSeries.coeff d (a (F i)) = 0) →
      ∀ A, Tendsto (fun j => (M A j).read a (M A j).laws k) atTop (𝓝 (cut A (L (t k))))

theorem stationary [l.IsCountablyGenerated] [CompleteSpace V]
    (hF : Flat F) (hZ : AnalyticAt ℝ Z 0) (hraw : BoundedCoeff l raw)
    (hbudget : Tendsto B l atTop)
    (hcut : Tendsto (fun A => L - (cut A).comp L) atTop (𝓝 0))
    (hobs : ∀ A j, (M A j).Observed l F j)
    (ht : Tracking l b M B raw L cut) (hr : Recovery b F M Z L cut) :
    Fixed.Stationary l b F (L ∘ Z) (fun s => L.compFormalMultilinearSeries (raw s)) := by
  intro c v hc hc₀ a ha hv m hm
  have h₀ : v 0 = 0 := by
    ext
    rw [hc.coeff_zero, hc₀]
    rfl
  obtain ⟨t, h⟩ := expands_of_analytic (hZ.comp_of_eq hc.analyticAt hc₀)
  refine ⟨L ∘ t, h.map L, ?_⟩
  intro k hk
  have he (i : ι) (d : ℕ) (hd : d ≤ k) := hm i d (hd.trans_lt hk)
  have hb := bounded_pull (bounded_fixed (l := l) v) hraw k
  have hu : Tendsto (fun s => L (pull raw (fun _ => v) s k)) l (𝓝 (L (t k))) := by
    apply reserve hcut hb
    intro A
    exact diagonal (y := fun j s => (M A j).read a ((M A j).actual s) k) hbudget
      (fun j => (hobs A j).limit hF ha he) (hr c v hc hc₀ a ha hv t h k he A)
      (ht v h₀ a ha hv k A)
  simpa only [pull, linear_coeff, Function.comp_apply] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
