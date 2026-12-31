module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Dyadic
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Relative
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Peak
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Bound the normalized insertion on a wall of radius one quarter of
the magnetic separation. Its initial cost and its entire intervening
history use the same inside level. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter MeasureTheory Direction Determinant PhaseDiagram Projection QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Bond (width)
open Heated.Rigid.Truncate (high high_le_one)
open Planar.Stress.Fixed (IsBoundedObservable)
open Synchronous (Reading)
open scoped ENNReal

variable {β ρ : ℝ} {s n k : ℕ → ℕ} {X : ℕ → Reading} {A : ℕ → ℝ}
local notation "ν" => XY.freeState β

theorem high_sub (β : ℝ) {p : ℕ} (hp : 0 < p) (V W : Reading) (r : ℕ) :
    high β p (V - W : Reading) r ≤ high β p V r + high β p W r := by
  have he : predict β (box (r-1)) (V-W) = predict β (box (r-1)) V - predict β (box (r-1)) W := by
    ext σ
    exact integral_sub ((IsBoundedObservable.of_continuous V.continuous).integrable _)
      ((IsBoundedObservable.of_continuous W.continuous).integrable _)
  rw [Reverse.high_eq _ _ _ hp, Reverse.high_eq _ _ V hp, Reverse.high_eq _ _ W hp, he]
  let μ := (Detect.freeCube β r).toMeasure
  have hv : MemLp (predict β (box (r-1)) V) p μ :=
    (predict β (box (r-1)) V).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact lpNorm_sub_le (g := predict β (box (r-1)) W) hv (by exact_mod_cast hp)

theorem spacing_top (hs : Tendsto s atTop atTop) (n k : ℕ → ℕ) :
    Tendsto (spacing s n k) (atTop.curry atTop) atTop := by
  refine tendsto_atTop.mpr fun N => eventually_curry_iff.mpr (.of_forall fun _ => ?_)
  filter_upwards [hs.eventually_ge_atTop N] with i hi
  exact hi.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem inside_grows (hn : Tendsto n atTop atTop) (j : ℕ) :
    Tendsto (fun i => n i - j) atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [hn.eventually_ge_atTop (a+j)] with i hi
  omega

theorem spacing_small (s k : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, s q.2 ≤ spacing s n k q / 8 := by
  refine eventually_curry_iff.mpr (.of_forall fun j => ?_)
  filter_upwards [mesh_small s (inside_grows hn (k j)) 16] with i hi
  rw [← twice_spacing s n k (j,i)] at hi
  omega

theorem quarter_support (k : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site)) (c : ℝ) :
    ∀ᶠ q : ℕ × ℕ in atTop.curry atTop,
      DependsOn (insertion ν s (fun i => n i - k q.1) X q.2 - c • (1 : Reading) : Reading)
        (box (spacing s n k q / 8) : Set Site) := by
  have he : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, DependsOn (X q.2) (box (s q.2) : Set Site) :=
    eventually_curry_iff.mpr (.of_forall fun _ => hx)
  filter_upwards [he,spacing_small s k hn] with q hq ht
  have hv := hq.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset ht))
  intro σ τ heq
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    insertion,normalized,hv heq]

theorem quarter_high (hμ : Detect.Row β ν) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32)
    (hs : Tendsto s atTop atTop) (hn : Tendsto n atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (hi : Initial β s X) (hh : Orbit.Inside (dyadic ν s X) n ((2:ℝ)^ρ) k A)
    (c : ℝ) {p : ℕ} (hp : 0 < p) :
    ∃ M : ℝ, ∀ᶠ q : ℕ × ℕ in atTop.curry atTop,
      high β p (insertion ν s (fun i => n i - k q.1) X q.2 - c • (1 : Reading) : Reading)
        (spacing s n k q / 4) ≤ M := by
  let P := max 128 p
  obtain ⟨s₀,C,hC,hb⟩ := Transfer.ball P p (le_max_left ..) hp (le_max_right ..) hρ hρ'
  obtain ⟨M,hM⟩ := hi P (le_max_left ..)
  let H := (2:ℝ)^ρ * 2
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two hρ) one_le_two
  have hH' := zero_lt_one.trans_le hH
  refine ⟨C*H*(16:ℝ)^ρ + |c|,eventually_curry_iff.mpr (.of_forall fun j => ?_)⟩
  let m (i : ℕ) := n i-k j
  filter_upwards [hs.eventually_ge_atTop s₀,hs.eventually_ge_atTop 1,hx,hM,
    (hh.height j).eventually_ge_atTop M,inner_record hh j,mesh_small s (inside_grows hn (k j)) 16]
    with i h₀ h₁ hX hM' hD hh' ht
  let r := spacing s n k (j,i)/4
  have he : 2 * spacing s n k (j,i) = mesh s m i := twice_spacing ..
  change 16 * s i ≤ mesh s m i at ht
  have hr : s i ≤ r := by unfold r; omega
  have hr' : 0 < r := h₁.trans hr
  have hr₁ : (r:ℝ) ≤ width 1 (mesh s m i) := by
    rw [width,one_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact_mod_cast (show r*4 ≤ mesh s m i by unfold r; omega)
  have hr₂ : (mesh s m i:ℝ) ≤ 16*(r:ℝ) := by
    exact_mod_cast (show mesh s m i ≤ 16*r by unfold r; omega)
  have hpos : 0 < D ν (X i) (width 1 (mesh s m i)) := record_positive one_pos hh'
  have hinit := initial_price (n := m) hρ hH'.le
    (hM'.trans (hD.trans (le_mul_of_one_le_left ((Heated.Rigid.Truncate.high_nonneg ..).trans
      (hM'.trans hD)) hH)))
  have hfin := hb hμ h₀ h₁ hr (by positivity) hX hinit (fun x hl hu =>
    history_price hρ zero_le_two h₁ hh' x hl (hu.trans hr₁))
  refine (high_sub β hp (insertion ν s m X i) (c • (1 : Reading)) r).trans (add_le_add ?_ ?_)
  · rw [insertion,normalized,Haar.high_smul β hp]
    exact Determinant.rescale (Nat.cast_pos.mpr hr') (by positivity) hpos (mul_pos hC hH')
      (by norm_num) hρ hr₂ (by rw [mul_assoc C H]; exact hfin)
  rw [Haar.high_smul β hp]
  exact mul_le_of_le_one_right (abs_nonneg _) (high_le_one hp hr' (1 : Reading).continuous
    (fun _ => by simp))

theorem quarter (hμ : Detect.Row β ν) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32)
    (hs : Tendsto s atTop atTop) (hn : Tendsto n atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (hi : Initial β s X) (hh : Orbit.Inside (dyadic ν s X) n ((2:ℝ)^ρ) k A) (c : ℝ) :
    ∃ M : ℝ, ∀ᶠ q : ℕ × ℕ in atTop.curry atTop, moment ν 8 (predict β
      (box (spacing s n k q / 4 - 1)) (insertion ν s (fun i => n i - k q.1) X q.2 -
        c • (1 : Reading))) ≤ M := by
  obtain ⟨m,C,hC,hc⟩ := Moment.compare
  obtain ⟨M,hM⟩ := quarter_high hμ hρ hρ' hs hn hx hi hh c (by decide : 0 < 8)
  refine ⟨C*M,?_⟩
  filter_upwards [hM,quarter_support (β := β) k hn hx c,
    (spacing_top hs n k).eventually_ge_atTop (4*m)] with q hq hq' hs'
  have h := (hc hμ).predict_infinite 0 (by omega : m ≤ spacing s n k q / 4)
    (by decide : 1 ≤ 8) (hq'.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))
  rw [← Moment.move_predict,Line.moveBy_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hq hC.le)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
