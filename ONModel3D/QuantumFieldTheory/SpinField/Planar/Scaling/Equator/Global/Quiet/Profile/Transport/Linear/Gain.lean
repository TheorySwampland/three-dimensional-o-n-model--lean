module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Linear.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Correction
import Mathlib.Tactic.Linarith

/-! The odd and even Taylor gains at the same small radius
used for the other member of the product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open MeasureTheory QFTInfra.Foundation Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report.External
open Response.Support (patch mem_patch)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : Grid.Law} {n : ℕ} {h : ℝ} {x : Point 2}
open Rigid.Special.WallFilter
open Response.Root (Scale)
open Selection.Network.Eliminate.Origin.Cap.Law
variable {A α κ K D : ℝ} {k r : ℕ} {R : Finset Site}
    {F G : Site → Observable}

open Response.Local (cost width WallGain gain_cost)
open Stokes (reportBox)
variable {d ε : ℝ} {j : ℕ} {Z : ℕ → Observable → ℝ → Prop}

private theorem gain (hg : WallGain ν d Z) (hd : 0 < d) (hε : 0 < ε)
    (he : d+(j:ℝ) = 3+ε) (hp : Parameters α κ) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let s := reportBox n A h
      let B := cost j A K 24 h
      ∀ X, Response.Local.Reading ν s X B → Z s X B → prediction X (inner n) ≤ C * h^(ε/2) := by
  obtain ⟨b,_,C,hC,hg'⟩ := hg
  have hh := reportScale_bound hp.alpha hp.kappa
  refine ⟨C * (206/(1/256):ℝ) ^ d * K,by positivity,?_⟩
  filter_upwards [absorb_depth hh hε A (24 + (3+ε)),(reach_tends hp hA).eventually hg',
    reach_fits hp hA (by norm_num : (0:ℝ) < 1/256) b,reach_ratio hp hA (by norm_num : (0:ℝ) < 1/256),scales hp hA]
      with n ha hg'' hb hr hs h s B X hX hZ
  have hh' : 0 < h := hs.spacing
  have hm : 0 < depth A h := zero_lt_one.trans_le hs.depth
  have hw : 0 < Response.Local.width A h := mul_pos hh' hm
  have hB : 0 ≤ B := by unfold B cost; positivity
  refine (hg'' X B hB hX hZ (inner n) hb).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr hd.le) hC.le) hB).trans ?_)
  rw [gain_cost hh' hm (by norm_num : (0:ℝ) < 206/(1/256)) C K 24 he]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem fee_gain (hg : WallGain ν d Z) (hd : 0 < d) (hε : 0 < ε)
    (he : d+(j:ℝ) = 3+ε) (hp : Parameters α κ) (hA : 0 ≤ A) (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let s := reportBox n A h
      let B := cost j A K 24 h
      ∀ {F : Site → Observable},
        (∀ x, IsBoundedObservable (F x)) →
        (∀ x, Response.Local.Reading ν s (F x) B ∧ Z s (F x) B) →
        Fee n F (C * h^(ε/2)) := by
  obtain ⟨C,hC,hg'⟩ := gain hg hd hε he hp hA hK
  refine ⟨C,hC,?_⟩
  filter_upwards [hg',reach_fits hp hA (by norm_num : (0:ℝ) < 1/256) 1]
    with n h₁ hfit h s B F hb hf
  rw [one_mul] at hfit
  exact ⟨hb,fun x => dependsOn_box_mono hfit (hf x).1.box.dependsOn,
    fun x _ => h₁ (F x) (hf x).1 (hf x).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
