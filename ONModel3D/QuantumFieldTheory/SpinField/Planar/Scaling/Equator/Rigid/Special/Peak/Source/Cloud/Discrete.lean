module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same sum of nearest-neighbor powers controls the discrete
moments and the limiting moments. The constants may depend on
the fixed holes but are independent of the mobile order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Peak.Wall (terminal)
open Mixed (Symbol slot Table)
open Source.Lattice (siteAt)
open Stress.Fixed (Observable)
open Critical
open Equator.Quiet.Profile.Insertion (Frame)

variable {m n : ℕ} {δ R M B C D β : ℝ} {F : Frame} {z : Fin m → Site}
    {X : Observable} {x : Config 2 n} {f : Point 2 → ℝ}

open NonGaussian

def discrete (F : Frame) (X : Observable) (v : Fin m → Symbol) (z : Fin m → Site)
    (f : Point 2 → ℝ) (x : Config 2 n) :=
  word F X v z x * ∏ i, f (x i)

theorem discrete_measurable (F : Frame) (X : Observable) (v : Fin m → Symbol)
    (z : Fin m → Site) (hf : Measurable f) (n : ℕ) :
    Measurable (discrete (n := n) F X v z f) := by
  have hm : Measurable (locations (n := n) F z) := by
    refine Measurable.of_eval fun i => ?_
    unfold locations
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact measurable_const
    intro j
    simp only [Fin.append_right, Function.comp_apply]
    exact (Lattice.site_measurable F).comp (measurable_pi_apply j)
  exact ((measurable_of_countable _).comp hm).mul
    (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i))

theorem discrete_nonzero {v : Fin m → Symbol} (hx : discrete F X v z f x ≠ 0) (i : Fin n) :
    f (x i) ≠ 0 := by
  intro he
  exact hx (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) he))

def amountPerLeg (D β δ M : ℝ) := D * (δ / 128)^(-β) * M

theorem amountPerLeg_pos (hD : 0 < D) (hδ : 0 < δ) (hM : 0 < M) (β : ℝ) :
    0 < amountPerLeg D β δ M := by unfold amountPerLeg; positivity

variable (v : Fin m → Symbol) (h : Tariff F X δ C B D β)
    (hf : Holes δ R M (F.position ∘ z) f) (hB : 0 < B) (hD : 0 < D)

include hf in
theorem discrete_supported (X : Observable) (n : ℕ) :
    Function.support (discrete (n := n) F X v z f) ⊆ cube R n :=
  fun _ hx i _ => hf.support _ (discrete_nonzero hx i)

include h hf hB hD

theorem discrete_bound (n : ℕ) :
    Bound β R (B^m * amountPerLeg D β δ M ^ n) 0 0 (discrete (n := n) F X v z f) := by
  filter_upwards [ae_free R n] with x hx
  have hp (i) := Real.rpow_pos_of_pos (near_pos hx i) (-β)
  refine ⟨fun i => near x i ^ (-β), fun i => ⟨(hp i).le, near_charge ..⟩, ?_⟩
  by_cases hh : discrete F X v z f x = 0
  · rw [hh, abs_zero]
    exact mul_nonneg (mul_pos (pow_pos hB _) (pow_pos (amountPerLeg_pos hD hf.size.1
      hf.positive β) _)).le (Finset.prod_nonneg fun i _ => (hp i).le)
  have ha : Apart δ (F.position ∘ z) x := ⟨hf.size, hf.fixed, hx,
    fun i j => hf.away i _ (discrete_nonzero hh j)⟩
  have hv : |∏ i, f (x i)| ≤ M^n := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hf.bound (x i))).trans_eq
      (Fin.prod_const _ _)
  rw [discrete, abs_mul]
  exact (mul_le_mul (h.bound v ha) hv (abs_nonneg _) ((abs_nonneg _).trans
    (h.bound v ha))).trans_eq (by rw [amountPerLeg, mul_pow]; ring)

variable (hb : β ∈ Ioo (1/2 : ℝ) (3/4))

include hb

theorem discrete_second (n : ℕ) :
    Second (volumeBox R n) ((B^m * amountPerLeg D β δ M ^ n)^2 * ((n : ℝ)^n * rate β R ^ n))
      (discrete F X v z f) :=
  (discrete_bound v h hf hB hD n).integral (by linarith only [hb.1]) hb.2
    (mul_pos (pow_pos hB _) (pow_pos (amountPerLeg_pos hD hf.size.1 hf.positive β) _)).le
    (discrete_measurable _ _ _ _ hf.measurable n).aestronglyMeasurable

theorem discrete_price (n : ℕ) :
    ‖(∫ x, discrete F X v z f x ∂volumeBox R n) / n.factorial‖ ≤
      ceiling (B^m) (amountPerLeg D β δ M) β R n :=
  Bound.coeff (discrete_bound v h hf hB hD n) hb
    (mul_pos (pow_pos hB _) (pow_pos (amountPerLeg_pos hD hf.size.1 hf.positive β) _))
    (discrete_measurable _ _ _ _ hf.measurable n).aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
