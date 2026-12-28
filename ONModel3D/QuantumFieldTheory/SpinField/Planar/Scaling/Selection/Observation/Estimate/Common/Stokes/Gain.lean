module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Cost

/-! A gain on a free wall transfers to the actual exterior probe.
The local moment bound may lose any fixed power of the hole size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction Filter MeasureTheory
open Mesh (Parameters depth)
open Response.Local (cost width WallGain Reading)
open Equator.Peak.Wall (terminal)
open Speed (error)

variable {ν : Mesh.Grid.Law} {α κ ξ σ A d ε K : ℝ} {j : ℕ}
    {Z : ℕ → Observable → ℝ → Prop}

theorem external_gain (hν : IsFreeBoundaryState betaChi ν)
    (hg : WallGain ν d Z) (hd : 0 < d) (hε : 0 < ε) (he : d+(j:ℝ) = 3+ε)
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (hK : 0 < K)
    (m : ℕ) (P p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let L := predictionRadius ξ σ t
      let B := cost j A (K*(error ξ t^σ)^(-P)) 24 h
      let r := reportBox n A h
      ∀ {x : Fin m → Site} {a : Site} {X : Observable},
        (∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i - x j‖) →
        (∀ i, 24*(L:ℝ) ≤ ‖a - x i‖) →
        Reading ν r X B → Z r X B → ∀ l : Fin m → Fin 2,
        |pairing ν X a (probe (varianceUnit ν (Threshold.twoPoint_nonneg hν)) n h l x)| ≤
          error ξ t ^ p := by
  obtain ⟨b,hb,C,hC,hgain⟩ := hg
  obtain ⟨D,hD,hw⟩ := prediction_bound hν m
  have hc := wall_cost hp hA hξ hξ₁ hσ hδ (mul_pos hD hC) hK hd hε he m P p
  filter_upwards [hc,scale hp hA,radius_bounds hξ hξ₁ hσ,
    ample hp hA hξ hξ₁ hσ hδ hb,(report_tendsto hp hA).eventually hgain]
    with t ht s hl hs h
  intro n u L B r x a X hx hy hX hZ l
  have hr : r ≤ L := (Nat.le_mul_of_pos_left _ hb).trans hs
  have hfit := (report_bounds s).1.trans (Nat.cast_le (α := ℝ) |>.mpr hr)
  have hu := s.spacing
  have hd' := zero_lt_one.trans_le s.depth
  have hB : 0 ≤ B := by
    have := Speed.error_pos ξ t
    unfold B cost width
    positivity
  have hi := hX.box.memLp.integrable (by norm_num)
  have h₁ := hw hl.1 hl.2.1 hu ((by norm_num : (1:ℝ) ≤ 4).trans s.length)
    hfit hx hy hX.box.measurable hi (dependsOn_box_mono hr hX.box.dependsOn) l
  have h₂ : prediction X L ≤ C * ((r:ℝ)/L)^d * B := h X B hB hX hZ L hs
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
  refine le_trans (le_of_eq ?_) ht
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
