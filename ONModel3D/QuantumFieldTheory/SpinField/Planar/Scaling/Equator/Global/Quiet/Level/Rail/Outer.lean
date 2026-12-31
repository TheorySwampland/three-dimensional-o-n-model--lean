module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the same exterior duration for both shifted profiles.
All dependence on the original latitude pair passes through a
continuous map into the curvature plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail

open Set Real MeasureTheory Biarc Filter
open Read (Detected detected_of_open)
open Loop (patch)
open Tip (Allow Total)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {X : H} {f : Frame} {w b e c t l a T : ℝ}

local notation "𝓜" => planeNet G.net

theorem shift_measurable (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum X)
    (he : e^2 = 1) (hf : -(3/4:ℝ) ≤ f.base 0) (hw : 2*w ≤ 1/100)
    (hy : Approximable (𝓜 (f.disk (2*w))).commutant) (c b : ℝ) :
    AEMeasurable (fun z => f.fee X 𝓜 (pair e c z) w b) (volume.restrict patch) := by
  let p := fun z : patch => pair e c z.val
  have hp : Continuous p :=
    ((Tip.bends_continuous he).fst.add continuous_const).prodMk (Tip.bends_continuous he).snd
  have hc := Tip.cut_open_on f hp
  have ho (w : ℝ) : IsOpen {z : patch × ℂ | z.2 ∈ f.disk w} :=
    (f.disk_open w).preimage continuous_snd
  have hs : IsOpen {z : patch × ℂ | z.2 ∈ f.outside (w/8)} :=
    (f.outside_open _).preimage continuous_snd
  have hb := f.disk_bounded hf hw
  have h₁ : Detected (fun z => f.lower (p z) w b) :=
    detected_of_open (((ho _).inter (hc 0)).inter (hs.union (hc b))) fun _ =>
      hb.subset fun _ h => h.1.1
  have h₂ : Detected (fun z => f.upper (p z) w b) :=
    detected_of_open ((ho _).inter ((hc 0).union ((ho _).inter (hc (-b))))) fun _ =>
      hb.subset inter_subset_left
  refine aemeasurable_restrict_of_measurable_subtype
    (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet patch) ?_
  refine Tip.measurable_gain m v hy h₁ h₂ (fun _ => f.lower_upper _ _ _)
    (fun _ => f.lower_rim m hr _ _ _) fun _ => ?_
  rw [Apart,VonNeumannAlgebra.commutant_commutant]
  exact m.planar.isotone inter_subset_left

def feeCost (a t l : ℝ) := 2^2 * ((2*t/l) * (2^2*a))

theorem shift_allow [TopologicalSpace.SeparableSpace H]
    (m : Seamless 𝓜) (hC : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum (ξ T)) (he : e^2 = 1)
    (hc : |c| = 6) (hl : Duration l) (hw : w ∈ Biarc.small) (hp : 0 < w)
    (ht : t ∈ Ioc 0 (l/2)) (ha : 0 ≤ a) (h : Total (ξ T) 𝓜 l w a)
    (j : ℝ) (hj : j^2 = 1) :
    Allow (fun z => (Frame.origin j hj).fee (ξ T) 𝓜 (pair e c z) w (Frame.width w t))
      (feeCost a t l) := by
  let f := Frame.origin j hj
  have hf : f.base = north := rfl
  have hw' : 2*w ≤ 1/100 := by linarith only [hw.2]
  have hf' : -(3/4:ℝ) ≤ f.base 0 := by rw [hf]; norm_num [north,triple_zero]
  have hy := exterior_matrix m hC hΩ (f.disk_open _) (f.disk_bounded hf' hw')
    (Frame.disk_nonempty hf (mul_pos two_pos hp))
  have ht' : 0 ≤ 2*t/l := div_nonneg (mul_nonneg zero_le_two ht.1.le) hl.size.1
  refine ⟨by unfold feeCost; positivity,_,shift_measurable m hr v he hf' hw' hy c _,
    .of_forall fun _ => le_rfl,?_⟩
  refine (shift_average he hc (fun p => f.fee (ξ T) 𝓜 p w (Frame.width w t))).trans ?_
  rw [feeCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2^2),ENNReal.ofReal_mul ht',
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2^2),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left
    ((Frame.external_bound m hC hΩ hr v hf hl hw hp ht).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h j hj) bot_le) bot_le)) bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail
end
