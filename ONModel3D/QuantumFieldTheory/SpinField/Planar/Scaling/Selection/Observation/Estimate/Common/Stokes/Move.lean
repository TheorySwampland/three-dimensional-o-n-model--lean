module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Endpoint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.L2
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Passing back to an individual tensor entry from its spatial
average. A single difference of translates pays the factor l on
each mirror before transfer to the common exterior wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction Filter
open Displacement (average average_error InBox)
open Change (Translates Wall smooth)
open Stress.Fixed.Shell (mirror mirror_nonneg)

variable {ν : Mesh.Grid.Law} {r l s L : ℕ} {U : Raw} {J B : ℝ}

private theorem entry_prediction {X : Observable}
    (h : Mesh.Grid.Controlled ν r B X) (hr : r ≤ s) (hs : 0 < s) : prediction X s ≤ B :=
  (prediction_le_integral hs h.bounded.1 (h.bounded.integrable _)).trans (Change.free_le h hr)

private theorem weighted_error (hν : IsFreeBoundaryState betaChi ν)
    (hJ : 0 < J) (hw : Wall ν J) (hU : Translates ν U r B)
    (hr : 0 < r) (hl : l ≤ r) (hs : 2 * (16*r) ≤ s) (hL : s ≤ L)
    (i j : Fin 3) :
    (s:ℝ)^4 * mirror ν
      ((fun σ => U σ i j) - (fun σ => smooth l U σ i j) : Observable) s ≤
      (3 * Displacement.rate * J) * ((L:ℝ)^3 * l * B) := by
  let X : Observable := fun σ => U σ i j
  have hX := hU.original i j
  have hx := hX.inBox
  have hB := hX.nonneg
  have hs' : 0 < s := by omega
  have ha := average_error hν hx (by omega : 8*r ≤ s) (by omega : 8*l ≤ s)
    hs' (S := box l) (f := id) ⟨0,mem_box_norm.mpr (by simp)⟩ (fun _ hv => hv)
  have hm := (hw r hr X hx.measurable hx.memLp hx.dependsOn (s/2) (by omega)).trans
    (mul_le_mul_of_nonneg_left (entry_prediction hX le_rfl hr) hJ.le)
  have ht := Displacement.rate_pos
  refine (mul_le_mul_of_nonneg_left (ha.trans
    (mul_le_mul_of_nonneg_left hm (by positivity))) (by positivity)).trans ?_
  calc
    _ = (3 * Displacement.rate * J) * ((s:ℝ)^3 * l * B) := by field_simp
    _ ≤ _ := by gcongr

theorem transfer_raw (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ {l L : ℕ} {U : Raw} {B : ℝ},
      Translates ν U r B → l ≤ r → 2*(16*r) ≤ L → ∀ i j : Fin 3,
        (L:ℝ)^4 * prediction (fun σ => U σ i j) L ≤
          (L:ℝ)^4 * prediction (fun σ => smooth l U σ i j) L +
          C * ((r:ℝ)^4 * B + (L:ℝ)^3 * l * B) := by
  have ht := Current.bounded_twist
  obtain ⟨J,hJ,hw⟩ := Stress.Fixed.Shell.mirror_bound_of_twist hν ht
  obtain ⟨F,hF,hf⟩ := (Stress.Fixed.Shell.detects hν ht).transfersL2 hν
    (predictionComparison ht) (by norm_num : (0:ℝ) ≤ 4)
  let G := 3 * Displacement.rate * J
  have hG : 0 < G := by have := Displacement.rate_pos; unfold G; positivity
  have hr : Tendsto (fun r : ℕ => 16*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by norm_num : 0 < 16)) tendsto_id
  refine ⟨F * (2*16^4 + G), by positivity,?_⟩
  filter_upwards [hr.eventually hf,eventually_gt_atTop 0] with r htr hr'
  intro l L V D hv hl hL i j
  let X : Observable := fun σ => V σ i j
  let Y : Observable := fun σ => smooth l V σ i j
  have hx := hv.original i j
  have hy := hv.average l i j
  have hD := hx.nonneg
  have h₀ : InBox ν (16*r) (X - Y) :=
    (hx.inBox.enlarge (by omega)).sub (hy.inBox.enlarge (by omega))
  have h₁ : prediction (X - Y) (16*r) ≤ D + D :=
    (Change.predict_sub hx.bounded hy.bounded _).trans (add_le_add
      (entry_prediction hx (by omega) (by omega)) (entry_prediction hy (by omega) (by omega)))
  have h₂ : (L:ℝ)^4 * prediction (X-Y) L ≤
      F * ((↑(16*r):ℝ)^4 * prediction (X-Y) (16*r) + G * ((L:ℝ)^3 * l * D)) := by
    simp only [Real.rpow_ofNat] at htr
    exact htr L hL _ h₀.measurable h₀.memLp h₀.dependsOn _ (by positivity)
      (fun _ hs he => weighted_error hν hJ hw hv hr' hl hs he i j)
  have h₃ : prediction X L ≤ prediction Y L + prediction (X-Y) L := by
    have h := prediction_add_le hy.bounded (hx.bounded.sub hy.bounded) L
    simpa only [X,Y,add_sub_cancel] using h
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl (h₂.trans ?_)
  rw [mul_assoc F]
  refine mul_le_mul_of_nonneg_left ?_ hF.le
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl).trans ?_
  push_cast
  linarith only [show 0 ≤ G * (r:ℝ)^4 * D by positivity,
    show 0 ≤ (L:ℝ)^3 * l * D by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
