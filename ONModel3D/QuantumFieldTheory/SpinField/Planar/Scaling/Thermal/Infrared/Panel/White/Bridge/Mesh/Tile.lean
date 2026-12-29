module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Belt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single moment estimate for both the forbidden strip and
the time cap of each sampled cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh

open MeasureTheory StatisticalMechanics Finset
open StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint)
open Length (in_band)
open Equator.Window.Bridge.Mesh (tile ends near_end tile_enlarged unit)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Relative (clock)
open Equator.Window.Ramp (Gap ball)
open Equator.Window.Ramp.Budget.Geometry (core cell)

variable {m : ℕ}

theorem tile_moment (ht : Current.BoundedTwist)
    (hm : Odd m) (hm' : 24 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Length.Band) {i R t w : ℕ} {Λ S D J : Finset Site} {c : Site}
      (g : Gap c R D) (a b : ↥Λ) (f : Site → ↥Λ),
      (R:ℝ)*Thermal.m β ≤ 1 → (t:ℝ)*Thermal.m β ≤ 1 → (∀ z ∈ S, (f z).val = z) →
      S ⊆ core g J w → 2^i ≤ t → 16 * (2:ℝ)^i ≤ g.width * R →
      a.val ∈ ball c R g.low → b.val ∉ ball c R g.high → b.val ∈ move c (box (2*R)) →
      ∀ (z : Site) {q : ℝ}, ((tile S (cell (2^i)) z).card:ℝ) / ((2:ℝ)^i)^3 ≤ q →
      (clock f).power (NonGaussian.Bridge.Occupation.law (freeGraph (in_band β.property).1.le Λ) a b)
        (tile S (cell (2^i)) z) m ≤
        C * ((R:ℝ)/2^i)^3 * twoPoint (XY.freeState β) (b.val-a.val) * (q^(1/24:ℝ) * unit (XY.freeState β) t)^m := by
  obtain ⟨C,hC,h⟩ := moment ht hm hm'
  refine ⟨C,hC,?_⟩
  intro β i R t w Λ S D J c g a b f hmR hmt hf hs hi hr hx hy hY z q hq
  obtain ⟨he,hd⟩ := ends g hx hy hY
  have hw : g.width * R ≤ (R:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by unfold Gap.width; linarith only [g.one,g.two])
  have hu : 8 * 2^i ≤ R := by
    have hp : 0 < (2:ℝ)^i := by positivity
    exact_mod_cast (show 8 * (2:ℝ)^i ≤ R by linarith only [hp,hr,hw])
  have ht' : 0 < unit (XY.freeState β) t :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hi)) _) ((Length.Return.Active.band β).amplitude_pos _)
  have hn := (Length.Return.Active.band β).twoPoint_nonneg (b.val-a.val)
  have h₁ : 2 * (2:ℝ)^i ≤ g.width*R/8 := by linarith only [hr]
  refine (h β (i := i) a b f hmR hmt (fun x hx => hf _ (mem_filter.mp hx).1)
    (tile_enlarged (by positivity) S z) hi hu he (h₁.trans hd) ?_).trans ?_
  · intro x hx'
    have hz := near_end g hx hy (hs (mem_filter.mp hx').1)
    exact ⟨h₁.trans hz.1,h₁.trans hz.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hq (by norm_num)) ht'.le) m)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh
