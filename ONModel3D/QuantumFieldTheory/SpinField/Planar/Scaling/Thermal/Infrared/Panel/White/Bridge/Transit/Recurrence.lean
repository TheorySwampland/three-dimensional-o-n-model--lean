module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Recurrence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Projection
import Mathlib.Tactic.Positivity

/-! The hit estimate and the high moment estimate are both applied
inside the same row, before summing over the centers in the sweep. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (twoPoint)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Relative (clock)
open Equator.Window.Ramp (Gap ball)
open Equator.Window.Ramp.Budget.Geometry (belt corner)
open Equator.Window.Bridge.Mesh (unit)
open Equator.Window.Bridge.Transit (scaled levels multiplicity_pos multiplicity ambient
  inside room outside centers penalty_sum region_overlap normalize centers_card)

variable {L d m : ℕ} {K : ℝ}

theorem recurrence (ht : Current.BoundedTwist)
    (hd : L+1 ≤ 2^d) (hk : 0 < K) (p : Projection.Protected L K)
    (hm : Odd (m+1)) (hm' : 24 < m+1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (β : Length.Band) {i R : ℕ} {Λ D : Finset Site} {c : Site}
      (g : Gap c R D) (a b : ↥Λ) (f : Site → ↥Λ), (R:ℝ) * Thermal.m β ≤ 1 →
      (∀ x ∈ belt g, (f x).val = x) →
      16 * (2:ℝ)^(i+d) ≤ g.width * R →
      a.val ∈ ball c R g.low → b.val ∉ ball c R g.high → b.val ∈ move c (box (2*R)) →
      let μ := NonGaussian.Bridge.Occupation.law (freeGraph (Length.in_band β.property).1.le Λ) a b
      let F := scaled μ (clock f) (belt g) (unit (XY.freeState β) (2^i))
      ∀ τ : ℝ, 0 < τ →
      (levels g (2^i):ℝ) * F τ ≤ A * (1/τ) * F (τ/2) +
        B * ((R:ℝ)/2^i)^6 * τ^m * twoPoint (XY.freeState β) (b.val-a.val) := by
  obtain ⟨C,hC,h⟩ := local_moment ht hd hm hm'
  have hL := multiplicity_pos L
  refine ⟨K * Real.exp 1 * (2*Equator.Window.Bridge.Transit.multiplicity L), K * 343 * C, by positivity, by positivity, ?_⟩
  intro β i R Λ D c g a b f hmβ hf hr ha hb hy μ F τ hτ
  let Γ := unit (XY.freeState β) (2^i)
  have hs : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hΓ : 0 < Γ := unit_pos β hs
  have hT : 0 < τ/Γ := div_pos hτ hΓ
  have hg := (Length.Return.Active.band β).twoPoint_nonneg (b.val-a.val)
  have hi : 2^i ≤ R := (pow_le_pow_right₀ one_le_two (Nat.le_add_right i d)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (ambient g hr))
  have hv := fun z hz => inside g hs (room g hd hr) (z := z) hz
  have hn := outside g hr ha hb
  have hm' : (2:ℝ)^i * Thermal.m β ≤ 1 := by
    simpa only [Nat.cast_pow,Nat.cast_two] using
      Length.window_mono (Length.in_band β.property) hi hmβ
  have hp (z) (hz : z ∈ centers g (2^i)) :=
    p β i hm' (corner (2^i) z) f hf (hv z hz) a b
      (fun h => hn.1 (hv z hz h)) (fun h => hn.2 (hv z hz h)) (τ/Γ) hT.le
  have hu := sum_le_sum hp
  rw [← mul_sum,← mul_sum] at hu
  have he := penalty_sum μ (clock f) hv
    (fun x _ => region_overlap _ hs x) hL.le hT m (h β g a b f hmβ hf hr ha hb hy)
  have hx := count_laplace (hβ := (Length.in_band β.property).1.le) g hs ha hb (clock f) hT.le
  apply normalize (by positivity) hg hk.le hC.le hτ hΓ (centers_card g hi)
  have hy' := (mul_le_mul_of_nonneg_left hx hΓ.le).trans
    (hu.trans (mul_le_mul_of_nonneg_left he hk.le))
  rwa [div_right_comm τ Γ 2] at hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit
