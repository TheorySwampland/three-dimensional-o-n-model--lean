module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the common slope and depth grid the two wall sums and the
bottom sum have the same upper bound, independent of the grid size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M κ d q₀ D : ℝ}

/-- Cost of one step before the two discrete sums. -/
def Motion (S : Finset Sweep.Site → ℝ) (M : ℝ) : Prop :=
  ∀ {r d w q t H : ℝ}, Move.Scale r d w q t H →
    0 < w → w ≤ 2*r →
    let u := (1-d)*r
    let δ := 16*q/d
    G S r w (q*r) - G S (2*r) w (q*r) ≤
      4 * min (G S (d/8*r) (d/8*r/8) (2*q^2*r)) (32 * |M| * q^4*r^2) +
      (2*flank S r q (2*u) (t+δ) (H-t*u) - 2*flank S r q (2*u) (t-δ) (H-t*u)) +
      (2*flank S r q (4*r+u) (-t+δ) (H+t*u) - 2*flank S r q (4*r+u) (-t-δ) (H+t*u)) +
      (2*base S r t (H+δ*u) - 2*base S r t (H-δ*u))

/-- The coefficient of the slit costs is fixed by the spare horizontal
width. Only the additive constant may depend on the small aspect ratio. -/
theorem expansion (hs : StripEntropy S M) (hm : Motion S M)
    (hd : d ∈ Ioc (0:ℝ) (1/2)) (hk : κ = 1-2*d)
    (hq₀ : 0 < q₀) (hu₀ : q₀ ≤ min (1/8000) (d^2/4096))
    (hD : 0 ≤ D) (ho : Opened S q₀ D)
    {D' : ℝ} (h₁ : D ≤ D') (h₂ : 32 * |M| ≤ D') :
    Rate.Expansion (G S) κ (d/8) (40960/d^2*400) D' q₀ := by
  intro r w q A hr hw hw' hq hu hA hg
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hu₀
  have hd₀ := hd.1
  have hδ : 16*q/d ≤ d/256 := by
    rw [div_le_iff₀ hd₀]
    linarith only [hu,hu₂]
  let u := (1-d)*r
  have hi : u ∈ Icc (r/2) r := by
    unfold u
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hd.2 hr.le,mul_pos hd₀ hr]
  rw [hk] at hw'
  have he : w ≤ 2*r := by linarith only [hw',mul_pos hd₀ hr,hr]
  let B := 400*(1+|Real.log q|)*(D'+A)
  have hD' := hD.trans h₁
  have hb : 0 ≤ B := by unfold B; positivity
  have hbound (W : ℝ) (hmin : r ≤ W) (hmax : W ≤ 5*r) (H : ℝ) (hH : H ∈ Icc (r/3) r) :
      2*flank S r q W (1/128) H - 2*flank S r q W (-(1/128)) H ≤ B := by
    have h := ho.wall hq₀ hu₁ hD hA hr hg hq (hu.trans hu₁) hmin hmax hH.1 hH.2
    have hle := mul_le_mul_of_nonneg_left (show D+2*A ≤ 2*(D'+A) by linarith only [h₁,hD])
      (show 0 ≤ 1+|Real.log q| by positivity)
    unfold B
    linarith only [h,hle]
  have hbottom (t : ℝ) (ht : t ∈ Icc (-d/256) (d/256)) :
      2*base S r t r - 2*base S r t (r/3) ≤ B := by
    have ht' : |t| ≤ 1/256 := abs_le.mpr
      ⟨by linarith only [ht.1,hd.2],by linarith only [ht.2,hd.2]⟩
    have h := ho.bed hq₀ hu₁ hD hA hr hg ht'
    unfold B
    linarith only [h,h₁,hD,hA,mul_nonneg (abs_nonneg (Real.log q)) (add_nonneg hD' hA)]
  let g := G S (d/8*r) (d/8*r/8) (2*q^2*r)
  have hh := Average.le (A := 4*min g (32 * |M| * q^4*r^2))
    (D := G S r w (q*r) - G S (2*r) w (q*r)) hr hi hd hq hδ hb
    (fun t H => 2*flank S r q (2*u) t H)
    (fun t H => 2*flank S r q (4*r+u) t H)
    (fun t H => 2*base S r t H)
    (fun H _ _ _ _ _ h => mul_le_mul_of_nonneg_left (flank_mono hs _ _ _ H h) zero_le_two)
    (fun H _ _ _ _ _ h => mul_le_mul_of_nonneg_left (flank_mono hs _ _ _ H h) zero_le_two)
    (fun t _ _ _ _ _ h => mul_le_mul_of_nonneg_left (base_mono hs _ t h) zero_le_two)
    (hbound _ (by linarith only [hi.1]) (by linarith only [hi.2,hr]))
    (hbound _ (by linarith only [hi.1,hr]) (by linarith only [hi.2]))
    hbottom (fun t ht H hH => hm ⟨hr,hd,hw',hq,hδ,
      abs_le.mpr ⟨by linarith only [ht.1],ht.2⟩,hH⟩ hw he)
  have hmin : min g (32 * |M| * q^4*r^2) ≤ min g (D'*q^4*r^2) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity))
  unfold g B at *
  linarith only [hh,hmin]

/-- The geometric parameters precede the small aspect ratio and
the constants in the prior separation bound. -/
theorem Motion.rule (hm : Motion S M) (hs : StripEntropy S M)
    (hi : ∀ {q : ℝ}, 0 < q → q ≤ 1/8000 → ∃ D : ℝ, 0 ≤ D ∧ Opened S q D)
    (hk : 1/8 ≤ κ) (hκ : κ < 1) : Rate.Rule (G S) κ := by
  let d := (1-κ)/2
  have hd : d ∈ Ioc (0:ℝ) (1/2) := by
    unfold d
    exact ⟨by linarith only [hκ],by linarith only [hk]⟩
  have hp := hd.1
  refine ⟨d/8,40960/d^2*400,min (1/8000) (d^2/4096),by positivity,
    by linarith only [hd.2],by positivity,by positivity,?_⟩
  intro q hq hu
  obtain ⟨D,hD,ho⟩ := hi hq (hu.trans (min_le_left _ _))
  refine ⟨max D (32 * |M|),hD.trans (le_max_left ..),?_⟩
  exact expansion hs hm hd (by unfold d; ring) hq hu hD ho (le_max_left ..) (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
