module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Taylor
import Mathlib.Tactic.Linarith

/-! A positive power remains after multiplying each local mirror gain
by the root intensity and translating the observations to the common wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open QFTInfra.LatticeMaximalCorrelation (shift)
open Filter
open Selection.Network.Eliminate.Origin.Cap.Law
open Response.Local (cost width WallGain gain_cost)
open Stokes (reportBox)
open Score (assemble assemble_price)

variable {ν : Grid.Law} {α κ A d ε K : ℝ} {j : ℕ} {Z : ℕ → Observable → ℝ → Prop}

private theorem gain (hg : WallGain ν d Z) (hd : 0 < d) (hε : 0 < ε)
    (he : d+(j:ℝ) = 3+ε) (hp : Parameters α κ) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let s := reportBox n A h
      let B := cost j A K 24 h
      ∀ X, Response.Local.Reading ν s X B → Z s X B → prediction X n ≤ C * h^(ε/2) := by
  obtain ⟨b,_,C,hC,hg'⟩ := hg
  have hh := reportScale_bound hp.alpha hp.kappa
  refine ⟨C * (206:ℝ) ^ d * K,by positivity,?_⟩
  filter_upwards [absorb_depth hh hε A (24 + (3+ε)),(reach_tends hp hA).eventually hg',
    reach_fits hp hA one_pos b,reach_ratio hp hA one_pos,scales hp hA]
      with n ha hg'' hb hr hs h s B X hX hZ
  simp only [one_mul,Nat.floor_natCast,div_one] at hb hr
  have hh' : 0 < h := hs.spacing
  have hm : 0 < depth A h := zero_lt_one.trans_le hs.depth
  have hw : 0 < width A h := mul_pos hh' hm
  have hB : 0 ≤ B := by unfold B cost; positivity
  refine (hg'' X B hB hX hZ n hb).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr hd.le) hC.le) hB).trans ?_)
  rw [gain_cost hh' hm (by norm_num : (0:ℝ) < 206) C K 24 he]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem assemble_gain (hg : WallGain ν d Z) (hd : 0 < d) (hε : 0 < ε)
    (he : d+(j:ℝ) = 3+ε) (hp : Parameters α κ) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let s := reportBox n A h
      let B := cost j A K 24 h
      ∀ {r : ℕ} {F : Site → Observable}, 16*n ≤ r →
        (∀ x, IsBoundedObservable (F x)) →
        (∀ x, Response.Local.Reading ν s (F x) B ∧ Z s (F x) B) →
        prediction (assemble n F) r ≤ C * h^(ε/2) := by
  obtain ⟨C,hC,hg'⟩ := gain hg hd hε he hp hA hK
  obtain ⟨D,hD,hD'⟩ := shift_price
  refine ⟨729 * (D*C),by positivity,?_⟩
  filter_upwards [hg',hD',reach_fits hp hA one_pos 1,eventually_gt_atTop 0]
    with n h₁ h₂ hfit hn h s B r F hr hb hf
  have hh : 0 < h := reportScale_pos ..
  simp only [one_mul,Nat.floor_natCast] at hfit
  rw [mul_assoc 729,mul_assoc D]
  refine assemble_price hn (by positivity) hb fun x hx => ?_
  obtain ⟨hX,hZ⟩ := hf x
  exact (h₂ hr hx (hb x) (dependsOn_box_mono hfit hX.box.dependsOn)).trans
    (mul_le_mul_of_nonneg_left (h₁ (F x) hX hZ) hD.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear
