module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Bill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise and total prediction costs on the actual moving shell.
The masking removes all sites outside the region of possible trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Budget.Trial
open Budget.Plan.Pulse (price)
open Budget.Plan.Scale (precision)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian
open scoped ENNReal

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m X α C : ℝ}
    {a : Budget.Plan.Reserve α J} {i : Fin n} {A : Finset Magnetic.Tag} {V : Finset Site}

namespace Problem

variable (g : Problem n M δ m B)

def record (i : Fin n) (u : Fin n → ℝ) (t : ℝ) :=
  (g.seen (i.val+1) (Function.update u i t)).toRight

theorem record_eq (i : Fin n) (u : Fin n → ℝ) (t : ℝ) :
    White.labels g.J (g.record i u t) = g.seen (i.val+1) (Function.update u i t) := by
  have he := Shell.labels_eq (g.seen (i.val+1) (Function.update u i t))
  rwa [g.seen_truth] at he

theorem info_nonneg (X : ℝ) (hb : 0 < B) (hδ : 0 < δ) (i : Fin n) (u : Fin n → ℝ) :
    0 ≤ g.info X i.val u :=
  (submodular (g.resamples hb) X).cmi_nonneg_of_disjoint
    (truth_disjoint (g.cost_order hδ i).1)

theorem pressure (hx : 0 < X) (hb : 0 < B) (hδ : 0 < δ) (hM : 0 < M) (hL : 0 < g.L)
    {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) (hv : V ⊆ g.center i)
    (ha : ∀ j ∈ A, j.2.1 ⊆ V) :
    (∀ x ∈ V, IntegrableOn (fun t => price g.μ X g.W g.J g.P (g.record i u t) A x)
      (Set.Icc (0:ℝ) 1)) ∧
    ∑ x ∈ V, (∫ t in Set.Icc (0:ℝ) 1, price g.μ X g.W g.J g.P (g.record i u t) A x) ≤
      6 * (2 * (M*X/g.L) * g.info X i.val u) := by
  let b := M*X/g.L
  let D := (g.seen i.val u).toRight
  let F := fun t => (g.Y (Function.update u i t)).weight
  let D' := fun t => D ∪ (Panel.mk (g.ring i) (F t)).read.toRight
  have hd : ∀ j ∈ D, j.1 ∈ g.W :=
    fun j hj => g.seen_local i.val u (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hj))
  have hw : g.ring i ⊆ g.W := (g.ring_outer hδ i).trans sdiff_subset
  have hg : V ⊆ g.ring i := hv.trans (g.middle_seen hδ i)
  have hb' : 0 ≤ b := by unfold b; positivity
  have hi := g.info_nonneg X hb hδ i u
  have h₁ : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1),
      Fisher.curve (g.color i) (g.initialWeight X i u) (g.velocity X i) t =
        Budget.Plan.Fisher.input X ⟨g.ring i,F t⟩ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact funext fun z => funext (g.curve_eq X i hu ht z)
  have h₂ : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1),
      Disjoint D (Panel.mk (g.ring i) (F t)).read.toRight := by
    refine ae_of_all _ fun t => disjoint_left.mpr fun j hj hj' => ?_
    exact g.fresh_current i u (Function.update u i t) j hj
      (Budget.Plan.Fisher.site_mem (Y := g.current i (Function.update u i t)) hj')
  have ht (z : g.Coordinates i) : Fisher.marker V z ≤ b * (g.L / M / X) := by
    rw [show b * (g.L / M / X) = 1 by unfold b; field_simp]
    unfold Fisher.marker
    split <;> simp
  have hs (z : g.Coordinates i) (hz : z.1.val ∉ g.center i) : Fisher.marker V z = 0 :=
    ite_eq_right (fun h => hz (hv h))
  have hm := g.magneticPrice_le hx.le hb hδ hu (fun j hj => (ha j hj).trans hv)
    hb' (Fisher.marker V) ht hs
  rw [amount,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*b)] at hm
  obtain ⟨hi',hc⟩ := Fisher.price_budget X (g.resamples hb) g.jin g.P_local hd
    (fun j hj => (ha j hj).trans (hg.trans hw)) hw hg (g.color i) (fun _ _ => rfl)
    (g.initialWeight X i u) (g.velocity X i) F h₁ h₂ (by positivity : 0 ≤ 2*b*g.info X i.val u) hm
  have he (x : Site) : (fun t => price g.μ X g.W g.J g.P (g.record i u t) A x) =ᵐ[
      volume.restrict (Set.Icc (0:ℝ) 1)] (fun t => price g.μ X g.W g.J g.P (D' t) A x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
    exact congrArg (fun d => price g.μ X g.W g.J g.P d A x) (g.report_tags i hu ht')
  refine ⟨fun x hx => (hi' x hx).congr (he x).symm, ?_⟩
  exact (sum_congr rfl fun x _ => integral_congr_ae (he x)).le.trans hc

end Problem

namespace Draw

variable {g : Problem n M δ m B} {hδ : 0 < δ} (w : Draw g hδ i ν a C p q s)

theorem reciprocal (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B) :
    boxSum ν B / g.L ≤
      2 * C^2 * (boxSum ν g.R / precision w.t.α ν g.R w.t.r) := by
  have hL : 0 < g.L := zero_lt_two.trans_le w.selected.large
  have hk := Budget.Plan.Scale.precision_pos hν w.t.α w.t.resolution.inner (hb.trans_le g.unit_le)
  have h₀ := w.lower_rate hν hb
  rw [← mul_div_assoc,div_le_div_iff₀ (Threshold.boxSum_pos hν _) (Threshold.boxSum_pos hν _)] at h₀
  rw [div_le_iff₀ hL,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hk]
  exact le_trans (le_of_eq (mul_comm _ _)) (h₀.trans_eq (by ring))

theorem control (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B) (hM : 0 < M)
    {u : Fin n → ℝ} (hu : u ∈ cube (Fin n)) (ha : ∀ j ∈ A, j.2.1 ⊆ w.W) :
    let X := boxSum ν B
    (∀ x ∈ w.W, IntegrableOn (fun t => price g.μ X g.W g.J g.P (g.record i u t) A x)
      (Set.Icc (0:ℝ) 1)) ∧
    ∑ x ∈ w.W, (∫ t in Set.Icc (0:ℝ) 1, price g.μ X g.W g.J g.P (g.record i u t) A x) ≤
      (24*M*C^2 * g.info X i.val u) * (boxSum ν g.R / precision w.t.α ν g.R w.t.r) := by
  intro X
  have hL : 0 < g.L := zero_lt_two.trans_le w.selected.large
  obtain ⟨hi,hc⟩ := g.pressure (Threshold.boxSum_pos hν B) hb hδ hM hL hu w.center ha
  have hs := g.info_nonneg X hb hδ i u
  refine ⟨hi,hc.trans ?_⟩
  have he := mul_le_mul_of_nonneg_left (w.reciprocal hν hb)
    (by positivity : 0 ≤ 12*M*g.info X i.val u)
  unfold X at he ⊢
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
