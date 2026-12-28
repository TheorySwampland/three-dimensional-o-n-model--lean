module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Withheld
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Charge

/-! Restoring both Gaussian panels on each visit. The old and new
labels may coincide, and both are covered by the joint precision cap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit.Withheld

open Finset StatisticalMechanics Scale
open NonGaussian (betaChi)
open Trial.Substitute (Comparison)
open Shell.Fisher (factor factor_pos)

variable {ν : State} {R : ℕ} {N X Z U₀ B E C γ : ℝ} {U V W J P Λ : Finset Site}
    {Y₀ Y : Panel} {σ : SpinConfiguration 2} {t : Grid ν R N} {q : t.Visit U}

theorem full (h : q.Withheld W ν X V J P Y₀ Y B) (a : Bridge.Calibration ν E C γ)
    (p : t.Prepared U₀ B) (hc : 500 * U₀ * factor E C γ * t.C ≤ B)
    (hw : W ⊆ V) (hx : 0 < X) (hz : 0 ≤ Z) (hprice : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h₀ : Y₀.Fits V Z) (hy : Y.Fits W Z) :
    q.Restored ν X V J P Y₀ Y
      (B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height q.i)) := by
  obtain ⟨hv,hd⟩ := Plan.limited hz h₀ hy hw
  have he := Comparison.pair_full a Y₀ Y h.comparison q.positive q.unit h.generated
    hx (by positivity) zero_le_one (p.reopen q.active hprice) hd hv h.inside h.free
  exact he.weaken (add_le_add le_rfl (p.pair_price q.active q.selected
    (T := q.cut) (Subset.refl _) (by positivity) hprice (factor_pos a).le hc))

theorem finite (h : q.Withheld W (volumeLaw betaChi Λ 0 σ) X V J P Y₀ Y B)
    (a : Bridge.Calibration ν E C γ) (p : t.Prepared U₀ B)
    (hc : 500 * U₀ * factor E C γ * t.C ≤ B)
    (hμ : ResamplesWindow betaChi V (volumeLaw betaChi Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hw : W ⊆ V) (hx : 0 < X) (hz : 0 ≤ Z) (hprice : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h₀ : Y₀.Fits V Z) (hy : Y.Fits W Z) :
    q.Restored (volumeLaw betaChi Λ 0 σ) X V J P Y₀ Y
      (B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height q.i)) := by
  obtain ⟨hv,hd⟩ := Plan.limited hz h₀ hy hw
  have he := Comparison.pair_finite a σ hμ hΛ Y₀ Y h.comparison q.positive q.unit
    h.generated hx (by positivity) zero_le_one (p.reopen q.active hprice) hd hv h.inside
    (fun x hx => (h.room x hx).trans (hw.trans hΛ)) h.free
  exact he.weaken (add_le_add le_rfl (p.pair_price q.active q.selected
    (T := q.cut) (Subset.refl _) (by positivity) hprice (factor_pos a).le hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit.Withheld
