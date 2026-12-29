module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Intensity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Taylor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a fixed distance the unsmoothed report tensor and its average over
a small lattice cube agree in prediction, in the physical normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction Filter
open Displacement (average average_error InBox)
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Common.Stokes
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Change (Translates Wall smooth)
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Mesh (Parameters depth)
open Mesh.Grid (entryPrice entryPrice_pos)
open Response.Root (Scale)
open scoped Topology

variable {ν : Mesh.Grid.Law} {r l s L k : ℕ} {U : Raw} {J B α κ A ρ : ℝ}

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

theorem rough (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ {l L : ℕ} {U : Raw} {B : ℝ},
      Translates ν U r B → l ≤ r → 2*(16*r) ≤ L → ∀ i j : Fin 3,
        (L:ℝ)^4 * prediction ((fun σ => U σ i j) - (fun σ => smooth l U σ i j) : Observable) L ≤
          C * ((r:ℝ)^4 * B + (L:ℝ)^3 * l * B) := by
  have ht := Current.bounded_twist
  obtain ⟨J,hJ,hw⟩ := Stress.Fixed.Shell.mirror_bound_of_twist hν ht
  obtain ⟨F,hF,hf⟩ := (Stress.Fixed.Shell.detects hν ht).transfersL2 hν
    (predictionComparison ht) (by norm_num : (0:ℝ) ≤ 4)
  let G := 3 * Displacement.rate * J
  have hG : 0 < G := by have := Displacement.rate_pos; unfold G; positivity
  have hr : Tendsto (fun r : ℕ => 16*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by norm_num : 0 < 16)) tendsto_id
  refine ⟨F * (2*16^4 + G),by positivity,?_⟩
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
  refine h₂.trans ?_
  rw [mul_assoc F]
  refine mul_le_mul_of_nonneg_left ?_ hF.le
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl).trans ?_
  push_cast
  linarith only [show 0 ≤ G * (r:ℝ)^4 * D by positivity,
    show 0 ≤ (L:ℝ)^3 * l * D by positivity]

theorem raw_smooth (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hρ : 0 < ρ) (hu : ρ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : Fin 3,
      let V := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A n
      let Y := Change.reading (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A n
      (⌊ρ*n⌋₊:ℝ)^3 * prediction ((fun σ => V σ i j) - (fun σ => Y σ i j) : Observable) ⌊ρ*n⌋₊
        ≤ η := by
  obtain ⟨C,hC,h⟩ := rough hν
  let D := entryPrice W k 2
  have hD : 0 < D := entryPrice_pos W hk 2
  have hh := reportScale_bound hp.alpha hp.kappa
  have hc := Mesh.absorb_depth hh zero_lt_one A 28
  have hz := hh.tendsto_zero.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/2))
  rw [Real.zero_rpow (by norm_num)] at hz
  have hz' := hz.const_mul (C * (103^4 + 1) * D * (2/ρ))
  rw [mul_zero] at hz'
  filter_upwards [scales hp hA,reach_fits hp hA hρ 32,(reach_tends hp hA).eventually h,
    half_floor hρ,hz'.eventually_le_const hη,hc] with n s hr htr hn hz hc
  intro i j V Y
  let u := reportScale α κ n
  let L := ⌊ρ*n⌋₊
  have hu₀ : 0 < u := s.spacing
  have hu₁ : u ≤ 1 := Mesh.reportScale_le_one ..
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn.1
  have hL' : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hn.2
  have hle : L ≤ n := (Nat.floor_le_floor
    (mul_le_of_le_one_left hn'.le hu)).trans_eq (Nat.floor_natCast n)
  let l := Change.radius (reportScale α κ) n
  have hl : l ≤ reportBox n A u := Change.radius_le (g := reportScale α κ)
    s.depth hu₀ hu₁ (by norm_num : (1:ℝ) ≤ 102)
  have hl' : (l:ℝ) ≤ n*u^8 := Nat.floor_le (by positivity)
  have hv := Change.net_translates hν W H hk s.length s.depth
  have hfit : 2 * (16*reportBox n A u) ≤ L := by rw [← mul_assoc]; exact hr
  have hq := htr hv hl hfit i j
  have hzero : prediction (0 : Observable) L = 0 := by
    have h := prediction_smul 0 (0 : Observable) L
    simpa only [zero_smul,abs_zero,zero_mul] using h
  have hx := scaled_transfer (Y := 0)
    (X := ((fun σ => V σ i j) - (fun σ => Y σ i j) : Observable)) s hu₁ hD hC (by exact_mod_cast hL') hle hl'
    (by rw [hzero,mul_zero,zero_add]; exact hq)
  rw [hzero,mul_zero,zero_add] at hx
  refine hx.trans (le_trans ?_ hz)
  have hd : 0 < depth A u := zero_lt_one.trans_le s.depth
  have hr' : (n:ℝ)/L ≤ 2/ρ := by
    rw [div_le_div_iff₀ hL' hρ]
    linarith only [hn.2]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hr' (by positivity)) ?_ (by positivity)
    (by positivity)
  simpa only [Real.rpow_one,Real.rpow_ofNat] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law
end
