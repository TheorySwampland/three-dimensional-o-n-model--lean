module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Error.Row

/-! # Prediction gains for nearby rows after the same deletion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White

open MeasureTheory Filter Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root
open Scaling.Equator.Window
open scoped ENNReal Classical

open Pulse Posterior
open StatisticalMechanics.LayerBridge.Exterior (read)
open NonGaussian.Bridge.Prediction (coord_cont)
open Posterior.Precision (integral_post)
local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

variable {I : Type} {C : I → Finset Site} {A B : Finset I} {S : Finset Site} {i : I}
    {r u K M d : ℝ} {k L : ℕ} {ν : Grid.Law}

def representative (C : I → Finset Site) (i : I) : Site :=
  if h : (C i).Nonempty then h.choose else 0

theorem representative_mem {z : Site} (hz : z ∈ C i) : representative C i ∈ C i := by
  have h : (C i).Nonempty := ⟨z,hz⟩
  rw [representative,dite_eq_left h]
  exact h.choose_spec

def anchor (C : I → Finset Site) (w : I → ℝ) (p : I × Fin 2) : Observable :=
  fun σ => w p.1 * Far.field (representative C p.1) p.2 σ

theorem continuous_anchor (C : I → Finset Site) (w : I → ℝ) (p : I × Fin 2) :
    Continuous (anchor C w p) :=
  continuous_const.mul (coord_cont p.2 (representative C p.1))

theorem gain_close (A B : Finset I) (h : close C S r i) (w : I → ℝ)
    (μ : Grid.Law) (X : Observable) :
    gain μ (read S) (retained C A B S r w i) X = 0 := by
  have he (ρ : Grid.Law)
      (p : Posterior.Precision.Sample (SpinConfiguration 2) (Coordinate C A B × Fin 2)) :
      Posterior.Precision.mean ρ (retained C A B S r w i) X p = ∫ x, X x ∂ρ.toMeasure := by
    rw [retained_zero A B h w]
    let T : Coordinate C A B × Fin 2 → Observable := 0
    let y := Posterior.Precision.report T p
    change (∫ x, X x ∂Posterior.Precision.post ρ T y) = _
    rw [integral_post ρ (S := T) (fun _ => measurable_const)]
    simp only [Posterior.posterior, Posterior.likelihood, T, Pi.zero_apply, sub_zero,
      integral_mul_const, integral_const, probReal_univ, one_smul]
    exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)
  simp [gain, Pulse.price, shiftMean, he]


variable [Fintype I] {w : I → ℝ} {Y : Bool → Ramp.Panel} {c v : Site}
    (h : Test ν M d c L v C A B w Y)

include h

theorem Test.diameter (hu : d ≤ u/128) (i : I) (x : Site) (hx : x ∈ C i)
    (z : Site) (hz : z ∈ C i) :
    ‖x-z‖ ≤ u * Block.width L / 128 :=
  (h.small i x hx z hz).trans ((mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans_eq
    (by ring))

theorem Test.ratio (hu : 0 < u) (hd : 4 ≤ u * Block.width L)
    (hk : d ≤ 1 / (k:ℝ)) {x y : Site} (hx : x ∈ C i) (hy : y ∈ C i) :
    ‖x-y‖ / (Cost.scale (u * Block.width L) : ℝ) ≤ (8/u) * (1/(k:ℝ)) := by
  have hs : 0 < (Cost.scale (u * Block.width L) : ℝ) := Nat.cast_pos.mpr (Cost.scale_pos hd)
  refine (div_le_iff₀ hs).mpr ((h.small i _ hx _ hy).trans ?_)
  have hh := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (Block.width L))
  have hl := Cost.scale_lower hd
  refine hh.trans ?_
  rw [mul_comm (8/u), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hu, mul_comm (Block.width L : ℝ)]
  linarith only [hl, hs]

theorem Test.retained_pair (hν : IsFreeBoundaryState betaChi ν)
    (hf : Far.Estimate ν K) (hK : 0 < K) (hu : 0 < u) (hu' : u ≤ 1)
    (hd : 4 ≤ u * Block.width L) (hs : d ≤ u/128) (hk : d ≤ 1 / (k:ℝ))
    {x y : Site} (hx : x ∈ C i) (hy : y ∈ C i) (S : Finset Site) (a : Fin 2) :
    let W := Block.width L
    let μ := Far.law (move (Block.center c L v) (box (20*W)))
    let g := retained C A B S (u*W) w i
    let t := Cost.scale (u*W)
    gain μ (read S) g (Far.field x a - Far.field y a) ≤
      K * (boxSum ν t / (t:ℝ)^3) * ((8/u) * (1/(k:ℝ))) ∧
    gain μ (read S) g (Far.field y a) ≤ K * (boxSum ν t / (t:ℝ)^3) := by
  intro W μ g t
  have hT : 0 ≤ boxSum ν t / (t:ℝ)^3 :=
    div_nonneg (Threshold.boxSum_pos hν t).le (by positivity)
  by_cases he : close C S (u * W) i
  · dsimp only [g]
    rw [gain_close A B he, gain_close A B he]
    exact ⟨by positivity,by positivity⟩
  have hv : 0 ≤ u * (W:ℝ) := by positivity
  have hw : u * (W:ℝ) ≤ W := mul_le_of_le_one_left (Nat.cast_nonneg _) hu'
  have hg := retained_cont C A B S (u*W) w i
  have h₀ (z : Site) (hz : z ∈ C i) (r : Site) (hr : r ∈ C i) :=
    hf (move (Block.center c L v) (box (20*W))) S z r t (Cost.scale_pos hd)
      (Cost.far_box hv hw (Block.Band.ball_subset_domain (by decide : 3 ≤ 4) (h.cover i hz)))
      (le_trans (h.diameter hs i z hz r hr) (by
        dsimp only [t, W]
        linarith only [Cost.scale_lower hd]))
      (far_pins hv hz he) _ g hg (retained_depends hv hz w) a
  have ha : Continuous (Far.field x a) := coord_cont a x
  have hb : Continuous (Far.field y a) := coord_cont a y
  refine ⟨(Pulse.Error.gain_le μ S hg (ha.sub hb)).trans ?_,
    (Pulse.Error.gain_le μ S hg hb).trans (h₀ y hy x hx).1⟩
  exact (h₀ x hx y hy).2.trans
    (mul_le_mul_of_nonneg_left (h.ratio hu hd hk hx hy) (mul_nonneg hK.le hT))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.White
end
