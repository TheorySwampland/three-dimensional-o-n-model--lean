module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Crown.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The cost of a single patch in the layer between the graphs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Crown

open Set Tent Section
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {j : ℕ}

variable {S : Finset Sweep.Site → ℝ} {α p₀ C : ℝ}

theorem cover (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (j : ℕ) (hσ : σ = 1 ∨ σ = -1) :
    box ⟨center x d j σ,f (center x d j σ)⟩ (width d j) (2*(factor K M*scale d j)) ⊆
      frame f x d K M := by
  rintro z ⟨hz,hy⟩
  change |z.re-center x d j σ| < width d j at hz
  change |z.im-f (center x d j σ)| < 2*(factor K M*scale d j) at hy
  have ht := scale_pos hd j
  have hc := center_bound (x := x) hd hσ j
  have hu : |center x d j σ-x| < d := by linarith only [hc,ht]
  have hv := span h hK hd hL hu (show |x-x| < d by simpa only [sub_self,abs_zero])
  have hF := zero_lt_one.trans_le (factor_ge hK hM)
  refine ⟨reach hd hσ j (by linarith only [ht,hz,(width_bound hd j).2]),?_⟩
  refine (abs_sub_le _ (f (center x d j σ)) _).trans_lt ?_
  have hb := mul_le_mul_of_nonneg_left (scale_le hd j) hF.le
  have ha := hv.trans (mul_le_mul_of_nonneg_left hu.le (by positivity))
  change _ < 4*factor K M*d
  have hk : 3*K ≤ factor K M := by unfold factor; linarith only [hK,hM]
  linarith only [hy,hb,ha,mul_le_mul_of_nonneg_right hk hd.le,mul_pos hF hd]

theorem price (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Chord.Control (fun z => f (x+z)) p d K L)
    (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (hd : 0 < d) (hL : d ≤ L)
    (hσ : σ = 1 ∨ σ = -1) {X : Set ℂ} (hX : X ⊆ belt f L d K M x) (hw : Sweep.Window X)
    (hz : ∀ z ∈ X, |z.re-x| ∈ Ico (node d j) (node d (j+1)) ∧ (j = 0 ∨ 0 ≤ σ*(z.re-x)))
    (hp : 2*M*scale d j/L ∈ Ioc (0:ℝ) (min p₀ (1/8)))
    (ha : ∀ {c : ℂ} {w L p : ℝ} {f : ℝ → ℝ} {A X : Set ℂ},
      p ∈ Ioc (0:ℝ) p₀ → Frame .affine (K+2*M+K) (ratio K M) c w L f → Cut f A →
      Test (ratio K M) p c w L f X → fee S (box c w (2*L)) X A ≤ C*p^α) :
    ∀ B : Set ℂ, MeasurableSet B →
      (∀ z ∈ box ⟨center x d j σ,f (center x d j σ)⟩ (width d j) (2*(factor K M*scale d j)),
        z ∈ cut f L d M x j ↔ z ∈ B) →
      fee S (frame f x d K M) X B ≤ C*(2*M*scale d j/L)^α := by
  intro B hB hb
  have hf := Section.frame h hK hM hd hL j hσ
  have ht : Test (ratio K M) (2*M*scale d j/L) ⟨center x d j σ,f (center x d j σ)⟩
      (width d j) (factor K M*scale d j) (base f L d M x j) X := by
    refine ⟨hw,fun z hv => ?_⟩
    exact thin hK hM hd hL hσ (hz z hv).1 (hz z hv).2 (hX hv).2.1 (hX hv).2.2.le
  have hc := isCut f L d M x j
  refine le_trans (localize hs he (window_frame _ _ _ _ _) (window_box _ _ _) hw hw
    hB hc.measurable (cover h hK hM hd hL j hσ) Subset.rfl ?_ (fun z hz _ => hb z hz))
    (ha ⟨hp.1,(le_min_iff.mp hp.2).1⟩ hf hc ht)
  intro z hz'
  obtain ⟨hl,hr⟩ := ht.thin z hz'
  have hpos := hf.pos
  have htau := (ratio_mem hK hM).1
  refine ⟨hl.trans_lt (sub_lt_self _ (by positivity)),?_⟩
  refine (abs_sub_le _ (base f L d M x j z.re) _).trans_lt ?_
  have hh := hf.height z.re (hl.trans (by linarith only [mul_pos htau hpos]))
  have hm := mul_le_mul_of_nonneg_right (le_min_iff.mp hp.2).2 hpos.le
  linarith only [hh,hm,hr,hpos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Crown
end
