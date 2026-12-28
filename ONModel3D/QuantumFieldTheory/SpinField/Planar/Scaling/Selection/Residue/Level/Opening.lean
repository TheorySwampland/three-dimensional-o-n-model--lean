module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

/-! The same actual degree and depth arrays that control a meeting
window suffice for finite stationary contact. The finite-site opening
at depth j compares only with the layer at that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Asymptotics Module Meet Meet.Weight Restriction
open scoped Topology

variable {ι : Type} [Fintype ι] {σ Ω X V R : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  {l : Filter σ} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
  {S : Space Ω V R} {M : ℕ → ℕ → Sample ι σ V} {Z : X → V}
  {A a : σ → ℝ} {N : σ → ℕ} {raw : σ → FormalMultilinearSeries ℝ X V}
  {layer : σ → ℕ → FormalMultilinearSeries ℝ X V}

def Opening (l : Filter σ) (b : Basis ι ℝ X) (M : ℕ → ℕ → Sample ι σ V)
    (N : σ → ℕ) (S : Space Ω V R) (layer : σ → ℕ → FormalMultilinearSeries ℝ X V) : Prop :=
  ∀ v : FormalMultilinearSeries ℝ ℝ X, v 0 = 0 →
    ∀ a : Terminal.Arc ι, IsLocalHom a → Fixed.Represents a (Fixed.chart b v) →
    ∀ k D : ℕ, ∀ τ : ℕ → σ, Tendsto τ atTop l →
      (fun j : ℕ => (j:ℝ)) =o[atTop] (fun j => (N (τ j) : ℝ)) →
      Tendsto (fun j => S.mask D (((layer (τ j) j).comp v).coeff k) -
        (M D j).read a ((M D j).actual (τ j)) k) atTop (𝓝 0)

theorem Opening.tracking (h : Opening l b M N S layer) (hA : Tendsto A l atTop)
    (he : ∀ i, Level l (S.degree X i) A N (fun s => raw s i) (fun s j => layer s j i)) :
    Tracking l b M N raw (ContinuousLinearMap.id ℝ V) (fun D => S.mask D) := by
  intro v h₀ a ha hv k D τ hτ hj
  have hd := difference (l := atTop) (k := k)
    (p := fun j => (S.mask D).compFormalMultilinearSeries (raw (τ j)))
    (q := fun j => (S.mask D).compFormalMultilinearSeries (layer (τ j) j))
    v (fun i _ => moving_cut (he i) hA D hτ hj)
  simpa only [linear_coeff, sub_add_sub_cancel, zero_add, pull, ContinuousLinearMap.id_apply] using
    hd.add (h v h₀ a ha hv k D τ hτ hj)

theorem stationary_of_levels [l.IsCountablyGenerated] [l.NeBot] [CompleteSpace V]
    (hF : Flat F) (hZ : AnalyticAt ℝ Z 0)
    (ha : PositiveScale l a) (hr : Room l a A N)
    (he : ∀ i, Level l (S.degree X i) A N (fun s => raw s i) (fun s j => layer s j i))
    (hobs : ∀ D j, (M D j).Observed l F j) (hop : Opening l b M N S layer)
    (hc : Calibrates b F M Z (ContinuousLinearMap.id ℝ V) (fun D => S.mask D)) :
    Fixed.Stationary l b F Z raw := by
  intro c v hv hv₀ α hα ht m hm
  obtain ⟨hA, hN⟩ := room_limit ha hr
  have h₀ : v 0 = 0 := by
    ext
    rw [hv.coeff_zero, hv₀]
    rfl
  obtain ⟨t, h⟩ := expands_of_analytic (hZ.comp_of_eq hv.analyticAt hv₀)
  refine ⟨t, h, ?_⟩
  intro k hk
  have hz (i : ι) (d : ℕ) (hd : d ≤ k) := hm i d (hd.trans_lt hk)
  refine uncut (S := S) (arc_tail v (fun i _ => (he i).decay hr)) (fun D => ?_)
  exact diagonal (y := fun j s => (M D j).read α ((M D j).actual s) k) hN
    (fun j => (hobs D j).limit hF hα hz)
    (hc.recovery c v hv hv₀ α hα ht t h k hz D)
    (hop.tracking hA he v h₀ α hα ht k D)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
