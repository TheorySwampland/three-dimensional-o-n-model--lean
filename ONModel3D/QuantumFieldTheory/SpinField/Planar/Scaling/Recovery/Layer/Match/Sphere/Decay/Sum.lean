module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Decay.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mean-square control of a normalized block observation. Both
the cutoff and the projection radius are chosen before the row
and the weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Decay

open Critical MeasureTheory StatisticalMechanics
open Scaling.Equator.Window.Prediction (gap)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress (ConformalLaw)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Filter

variable {μ : FieldLaw 2} {Δ α c r W ξ : ℝ} {X U : Row} {m q t : ℕ}

private theorem expand (μ : FieldLaw 2) (S : Finset Site) (Y : Site → Row)
    (hY : ∀ i, (Y i).square μ) (w : Site → ℝ) (a : ℝ) :
    (∫ ω, (∑ i ∈ S, w i * (a * (Y i).apply ω))^2 ∂μ.toMeasure) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * (a^2 * Row.pair μ (Y i) (Y j)) := by
  have hi (i j : Site) : Integrable (fun ω =>
      w i * (a * (Y i).apply ω) * (w j * (a * (Y j).apply ω))) μ.toMeasure := by
    refine (((hY i).product (hY j)).const_mul (w i * w j * a^2)).congr
      (ae_of_all _ fun ω => ?_)
    dsimp only
    ring
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Row.pair,← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; ring)

private theorem collect {A B : ℝ} (μ : FieldLaw 2) (Y : Site → Row)
    (hY : ∀ i, (Y i).square μ) (w : Site → ℝ) (a : ℝ)
    (hw : ∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : ∀ i j, gap i j ≤ t → a^2 * |Row.pair μ (Y i) (Y j)| ≤
      A * (width m:ℝ)^2 / (1+(gap i j:ℝ))^2)
    (hf : ∀ i j, t < gap i j → a^2 * |Row.pair μ (Y i) (Y j)| ≤ B) :
    (∫ ω, (∑ i ∈ box m, w i * (a * (Y i).apply ω))^2 ∂μ.toMeasure) ≤
      W^2 * (26 * A * ((1+(t:ℝ))/width m) + B) := by
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  rw [expand μ _ Y hY]
  let K := (W / (width m:ℝ)^3)^2
  have hs (i : Site) (hi : i ∈ box m) :
      (∑ j ∈ box m, w i * w j * (a^2 * Row.pair μ (Y i) (Y j))) ≤
        K * (26 * (1+(t:ℝ)) * (A * (width m:ℝ)^2) + (box m).card * B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (radial_sum (box m) i t
      (mul_nonneg hA (sq_nonneg _)) (fun j _ => hn i j) (fun j _ => hf i j) hB) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),show K = _ from sq (W / (width m:ℝ)^3)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hw i hi) (hw j hj) (abs_nonneg _)
      ((abs_nonneg _).trans (hw i hi))) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  refine (Finset.sum_le_sum hs).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,box_card,show 2*m+1 = width m from rfl,Nat.cast_pow]
  unfold K
  field_simp

/-- The cutoff is in fine cell units. Its radius determines which
projection has to vanish. -/
theorem block (hp : Positive μ Δ) (hc : ConformalLaw μ Δ) (hΔ : Δ ≤ 1)
    (hu : U.localCell) (hx : X.localCell) (hs : X.square μ) (h : CellPowers μ Δ α c r X U)
    (hq : 16 ≤ q) (hr : 16 ≤ r * q) (ht : q ≤ t) (hb : t ≤ width m)
    (hz : Sphere.coefficient μ Δ (scaleAt (t:ℝ) (by exact_mod_cast (show 0 < t by omega)))
      (X.anchor Δ) (U.anchor Δ) = 0)
    (w : Site → ℝ) (hw : ∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) :
    (∫ ω, (∑ i ∈ box m, w i * (((width m:ℝ)^Δ) * (X.translate Δ (embed i)).apply ω))^2
      ∂μ.toMeasure) ≤ total α W 1 1 (cost μ α c U) 0 (width m) q t * Row.pair μ X X := by
  have hn := Row.pair_nonneg μ X
  have hP := cost_nonneg μ α h.positive U
  have ht' : 0 < t := by omega
  have hr' : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith only [hr] : 0 ≤ r * q)
    (Nat.cast_pos.mpr (show 0 < q by omega))
  have hd := radius (Nat.cast_pos.mpr ht')
    (hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hr'))
  have hY (i : Site) : (X.translate Δ (embed i)).square μ := hs.move hc hx.1 _ _
  refine (collect μ _ hY w ((width m:ℝ)^Δ) hw
    (mul_nonneg hn (Match.coefficient_nonneg (C := 1) (K := 0) (q := q) zero_le_one hP))
    (show 0 ≤ Row.pair μ X X * (farCost 1 1 (cost μ α c U) * saving α (width m) t) by
      unfold farCost saving; positivity) ?_ (fun i j => far hp hc hΔ hx hs h hu.1 ht' hb hd hz)).trans_eq ?_
  · intro i j hij
    refine (near hp hc hΔ hx hs h hq hr (width_pos m) (hij.trans hb)).trans ?_
    rw [mul_assoc (Row.pair μ X X),mul_div_assoc (Row.pair μ X X)]
    refine mul_le_mul_of_nonneg_left ?_ hn
    have he : (q:ℝ)^2 ≤ Match.coefficient 1 1 (cost μ α c U) 0 q := by
      unfold Match.coefficient nearCost
      linarith only [hP]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (sq_nonneg _)
  unfold total
  ring

/-- A single radius works uniformly in the row and the stencil. -/
theorem small (hp : Positive μ Δ) (hc : ConformalLaw μ Δ) (hΔ : Δ ≤ 1)
    (hα : 0 < α) (hc₀ : 0 < c) (hr : 0 < r) (hu : U.localCell)
    (W : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∃ s : Spacing, s.val ≤ r ∧
      ∀ X : Row, X.localCell → X.square μ → CellPowers μ Δ α c r X U →
        Sphere.coefficient μ Δ s (X.anchor Δ) (U.anchor Δ) = 0 →
        ∀ w : Site → ℝ, (∀ i ∈ box m, |w i| ≤ W / (width m:ℝ)^3) →
        (∫ ω, (∑ i ∈ box m, w i * (((width m:ℝ)^Δ) * (X.translate Δ (embed i)).apply ω))^2
          ∂μ.toMeasure) ≤ ξ * Row.pair μ X X := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 16 (16/r))
  have hq₁ : 16 ≤ q := by exact_mod_cast (le_max_left _ _).trans hq.le
  have hq₂ : 16 ≤ r * q := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp ((le_max_right _ _).trans hq.le)
  obtain ⟨N,_,hN⟩ := total_small 1 0 W q 0 zero_le_one (cost_nonneg μ α hc₀ U) hα hξ
  filter_upwards [hN] with m hm
  obtain ⟨ht,hb,he⟩ := hm
  have ht' : 0 < width m/N := by omega
  refine ⟨scaleAt _ (Nat.cast_pos.mpr ht'),radius _ (hq₂.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hr.le)),fun X hx hs h hz w hw => ?_⟩
  exact (block hp hc hΔ hu hx hs h hq₁ hq₂ ht hb hz w hw).trans
    (mul_le_mul_of_nonneg_right he (Row.pair_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Decay
end
