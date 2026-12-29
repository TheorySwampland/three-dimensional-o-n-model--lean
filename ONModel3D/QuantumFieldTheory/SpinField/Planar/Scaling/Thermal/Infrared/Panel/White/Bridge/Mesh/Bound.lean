module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Exception
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Excess
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pay both upper tails using the two deterministic partitions.
Only the lower time tail is left for the protected transit estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh

open MeasureTheory StatisticalMechanics Finset Filter
open StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint)
open Length (in_band)
open Equator.Window Equator.Window.Bridge.Mesh
open Equator.Window.Ramp.Budget.Plan.Scale (D radius_one)
open NonGaussian.Bridge (freeGraph ordinary)
open NonGaussian.Relative (clock)
open Ramp (Gap ball)
open Ramp.Budget.Geometry (core cell)
open scoped ENNReal

variable {η σ β : ℝ}

theorem threshold_eq {β : Length.Band} {r R : ℕ} {N : ℝ}
    (hr : 1 ≤ r)
    (hN : 1 < N) (he : N = (R:ℝ)/r) (η : ℝ) :
    threshold (XY.freeState β) r N η = unit (XY.freeState β) R / (2*N^(2*η)*unit (XY.freeState β) r) := by
  have hn := zero_lt_one.trans hN
  have hb := (Length.Return.Active.band β).amplitude_pos r
  have hB := (Length.Return.Active.band β).amplitude_pos R
  have hu : (Equator.Window.Ramp.Budget.Plan.Scale.radius r N 1) = R := by rw [he,radius_one hr]
  rw [threshold,D,hu,Real.rpow_sub hn,Real.rpow_sub hn,Real.rpow_ofNat,
    Real.rpow_logb hn hN.ne' (div_pos hb hB)]
  unfold unit
  rw [show N^3 = ((R:ℝ)/r)^3 by rw [he]]
  field_simp

theorem threshold_mul {β : Length.Band} {r R : ℕ} {N : ℝ}
    (hr : 1 ≤ r)
    (hN : 1 < N) (he : N = (R:ℝ)/r) (η : ℝ) :
    threshold (XY.freeState β) r N η * (2*(N^η * unit (XY.freeState β) r)) = unit (XY.freeState β) R / N^η := by
  have hn := zero_lt_one.trans hN
  have hu := (show 0 < unit (XY.freeState β) r from
    mul_pos (pow_pos (Nat.cast_pos.mpr hr) _) ((Length.Return.Active.band β).amplitude_pos _))
  rw [threshold_eq (β := β) hr hN he,show 2*η = η+η by ring,Real.rpow_add hn]
  field_simp

theorem words (ht : Current.BoundedTwist)
    (hη : 0 < η) (hσ : 100*η ≤ σ) (hσ' : σ ≤ 1)
    (hβ : 0 < β) (hβ' : 100*β ≤ η) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (τ : Length.Band) {R i w : ℕ} {D J V Λ : Finset Site} {c : Site}
      (g : Gap c R D), (R:ℝ)*m τ ≤ 1 → (R:ℝ)/2^i = N → 1/g.width ≤ N^β →
      V ⊆ core g J w → ((core g J w \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      ∀ (a b : ↥Λ) (f : Site → ↥Λ), (∀ z ∈ core g J w, (f z).val = z) →
      a.val ∈ ball c R g.low → b.val ∉ ball c R g.high → b.val ∈ move c (box (2*R)) →
      (NonGaussian.Bridge.Occupation.law (freeGraph (in_band τ.property).1.le Λ) a b).real
        (short J (core g J w) f (unit (XY.freeState τ) R/N^η)) ≤ (1/N^k * twoPoint (XY.freeState τ) (b.val-a.val))/3 →
      ∃ S : Set (List ↥Λ),
        (∑' u, S.indicator (ordinary (freeGraph (in_band τ.property).1.le Λ) 1 a b) u) ≤
          ENNReal.ofReal (1/N^k) * ENNReal.ofReal (twoPoint (XY.freeState τ) (b.val-a.val)) ∧
        ∀ u ∉ S, (∀ z ∈ u, z.val ∉ J) →
          threshold (XY.freeState τ) (2^i) N η ≤ (Ramp.Budget.Geometry.visited (2^i) V u).card := by
  obtain ⟨m,hm,hm',hk⟩ := order hη k
  obtain ⟨C,hC,h⟩ := tile_moment ht hm hm'
  filter_upwards [eventually_ge_atTop (343:ℝ),eventually_ge_atTop (3*C),
    (tendsto_rpow_atTop hβ).eventually_ge_atTop 343,
    (tendsto_rpow_atTop (div_pos hη (by norm_num : (0:ℝ) < 4))).eventually_ge_atTop 2]
    with N hn hc hb h₂
  intro τ R i w D J V Λ c g hmass hr hw hv he a b f hf hx hy hY hs
  let E := core g J w \ V
  let μ := NonGaussian.Bridge.Occupation.law (freeGraph (in_band τ.property).1.le Λ) a b
  let G := twoPoint (XY.freeState τ) (b.val-a.val)
  have hg : 0 ≤ G := (Length.Return.Active.band τ).twoPoint_nonneg _
  have hn' : 1 < N := by linarith only [hn]
  have hp := zero_lt_one.trans hn'
  have hi : 2^i ≤ R := by
    exact_mod_cast (one_le_div (by positivity : (0:ℝ) < 2^i)).mp (hn'.le.trans_eq hr.symm)
  have hR := (one_le_pow₀ (n := i) (by decide : 1 ≤ (2:ℕ))).trans hi
  obtain ⟨j,hij,hj,hj'⟩ := partition g hn'.le hb (by linarith only [hσ,hσ',hβ']) hr hw
  have hwR : g.width * R ≤ (R:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by unfold Gap.width; linarith only [g.one,g.two])
  have hjR : 2^j ≤ R := by
    exact_mod_cast (show (2:ℝ)^j ≤ R by
      linarith only [hj,hwR,show 0 < (2:ℝ)^j by positivity])
  have hmi := Length.window_mono (in_band τ.property) hi hmass
  have hu : 0 < unit (XY.freeState τ) R :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hR) _) ((Length.Return.Active.band τ).amplitude_pos _)
  have hv' : 0 < unit (XY.freeState τ) (2^i) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (by positivity)) _) ((Length.Return.Active.band τ).amplitude_pos _)
  have hη' : η ≤ 1 := by linarith only [hσ,hσ']
  have hw' : 16 * (2:ℝ)^i ≤ g.width * R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hij) (by positivity)).trans hj
  have hi' : ((V.image (cell (2^i))).card:ℝ) ≤ N^4 := by
    refine (cell_count g hv hi).trans ?_
    rw [hr,pow_succ' N 3]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have ht' : (R:ℝ)/2^j ≤ N := hj'.trans (Real.rpow_le_self_of_one_le hn'.le
    (by linarith only [hσ,hσ',hβ']))
  obtain ⟨hl,hq⟩ := coarser (j := j) g (show E ⊆ core g J w from sdiff_subset)
    hn'.le hb hβ' hσ hjR hj' he hη
  have heq : N = (R:ℝ)/(↑(2^i:ℕ):ℝ) := by rw [Nat.cast_pow,Nat.cast_two,hr]
  refine exception (freeGraph (in_band τ.property).1.le Λ) a b (cell (2^i)) m m hv
    (fun z hz => hf z (hv hz)) (by positivity) (by positivity)
    (threshold_mul (β := τ) (one_le_pow₀ one_le_two) hn' heq η).le ?_ (by positivity)
  have ht₁ : (clock f).power μ E m / (unit (XY.freeState τ) R/N^η/2)^m ≤ 1/N^k*G/3 := by
    refine wall_fee hk (by omega) hn'.le hc hC.le hg hη' h₂ hu hl (by positivity) hq ?_
    intro z _
    have he' : ((tile E (cell (2^j)) z).card:ℝ) ≤ E.card :=
      Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have hh := h τ g a b f hmass hmass (fun x (h : x ∈ E) => hf x (sdiff_subset h))
      sdiff_subset hjR hj hx hy hY z (div_le_div_of_nonneg_right he' (by positivity))
    have h3 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ R/2^j) ht' 3
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 hC.le) hg) (by positivity))
  have ht₂ : (∑ z ∈ V.image (cell (2^i)),
      (clock f).power μ (tile V (cell (2^i)) z) m / (N^η*unit (XY.freeState τ) (2^i))^m) ≤
        1/N^k*G/3 := by
    refine cell_fee hk hn'.le hc hC.le hg hη hv' hi' ?_
    intro z _
    have hq' : ((tile V (cell (2^i)) z).card:ℝ) / ((2:ℝ)^i)^3 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast tile_card (by positivity) V z)
    have hh := h τ g a b f hmass hmi (fun x (h : x ∈ V) => hf x (hv h)) hv le_rfl hw' hx hy hY z hq'
    rw [hr,Real.one_rpow,one_mul] at hh
    exact hh
  exact (add_le_add (add_le_add hs ht₁) ht₂).trans_eq (by unfold G; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh
