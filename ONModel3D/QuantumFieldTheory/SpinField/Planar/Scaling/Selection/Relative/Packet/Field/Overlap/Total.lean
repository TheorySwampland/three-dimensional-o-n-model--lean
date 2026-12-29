module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Total.Sum
import Mathlib.Tactic.Ring

/-! Combine the signed responses of all sites of a block, with the
volume cost measured against the original fine letter norm. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet Stress Critical Recovery.Smooth.Exterior StatisticalMechanics
open Overlap
open Meet.Restart.Layer (translate)
open Planar.Recovery.Strong.Magnetic (info)

variable {A : Type} [Fintype A] {r n : ℕ} {J : Channel (width r) A}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {μ : FieldLaw 2} {W : Reader A} {a u Δ : ℝ}


open Recovery.Layer.Match.Stair (point)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open QFTInfra.Foundation
open Annulus
open scoped ENNReal

namespace Overlap

omit [Nonempty A] in
private theorem expansion_abs (q : Letters A) (f : (↥(box n) → A) → ℝ) (p : ℕ) :
    lpNorm ((Hilbert.tests q).expand (box n) (fun x => |f x|)) p q.toMeasure ≤
      lpNorm ((Hilbert.tests q).expand (box n) f) p q.toMeasure := by
  let F := (Hilbert.tests q).expand (box n) f
  have he : ⇑((Hilbert.tests q).expand (box n) (fun x => |f x|)) =ᵐ[q.toMeasure] |⇑F| := by
    filter_upwards [Meet.Terminal.evaluate_word q (box n) f,
      Meet.Terminal.evaluate_word q (box n) (fun x => |f x|)] with z hz hg
    change _ = |F z|
    rw [hg,show F z = _ from hz]
    rfl
  rw [← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm,lpNorm_abs (Lp.memLp F).aestronglyMeasurable]

omit [Nonempty A] in
private theorem child_jensen (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ J q W a)
    (f : (↥(box n) → A) → ℝ) (p : ℕ) (hp : 0 < p) (i : Site) :
    lpNorm (fun ω => 2 * mean W n (fun x => |f x|) (child Δ r ω i)) p μ.toMeasure ≤
      2 * lpNorm ((Hilbert.tests q).expand (box n) f) p q.toMeasure := by
  let g := mean W n (fun x => |f x|)
  have hg := mean_mem W n (fun x => |f x|) μ p
  have hj := Mixture.preserving hμ r i
  have he : lpNorm (g ∘ (fun ω => child Δ r ω i)) p μ.toMeasure = lpNorm g p μ.toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hj)
  change lpNorm ((2:ℝ) • (g ∘ (fun ω => child Δ r ω i))) _ _ ≤ _
  rw [lpNorm_const_smul,he]
  change ‖(2:ℝ)‖ * lpNorm g p μ.toMeasure ≤ _
  rw [Real.norm_of_nonneg two_pos.le]
  exact mul_le_mul_of_nonneg_left ((mean_norm hw.draw hp n _).trans (expansion_abs q f p)) two_pos.le

private theorem tiled_child (Δ : ℝ) (r : ℕ) (H : Field 2 → ℝ) :
    (∑ i : ↥(box r), fun ω => H (child Δ r ω i.val)) = tiled r (H ∘ Sensor.D Δ r) := by
  funext ω
  rw [Finset.sum_apply,tiled]
  refine sum_congr rfl fun i _ => ?_
  change H (move (Stress.Fixed.Construction.Mesh.Root.embed i.val) (Sensor.D Δ r ω)) =
    H (Sensor.D Δ r (move (point r i.val) ω))
  rw [D_move,point,smul_inv_smul₀ (show (width r:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (width_pos _).ne')]

theorem total (J : Channel (width r) A) (hj : J.push q = q)
    (hc : Mixing.Interior J) (hh : Homogeneous q)
    (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ J q W a)
    (hi : ∀ j ∈ J.cell, ‖j‖ + 1/2 ≤ (width r:ℝ)*a)
    (hn : 0 < a ∧ a + 2*((n:ℝ)+1)/(width r:ℝ) < u ∧ u < 1/2)
    (f : (↥(box n) → A) → ℝ) :
    ∃ V : Field 2 → A → ℝ,
      (∀ b, Measurable[information (core u)] (fun ω => V ω b)) ∧
      (∀ ω, ∑ b, V ω b = 0) ∧
      (∃ C, ∀ ω, Variation V ω ≤ C) ∧
      (∀ p : ℕ, 0 < p → lpNorm (Variation V) p μ.toMeasure ≤
        2*(width r:ℝ)^3 * lpNorm ((Hilbert.tests q).expand (box n) f) p q.toMeasure) ∧
      Report μ W (∑ i ∈ box r,
        Orbit.step hj (translate hh i ((Hilbert.tests q).expand (box n) f)))
        (Annulus.tiled r (mean W n f ∘ Sensor.D Δ r)) V := by
  choose V hV hz hv hr using overlap J hj hc hh hμ hw hi hn f
  let M := ∑ x, |f x|
  have h₁ (i : ↥(box r)) (ω) : Variation (V i) ω ≤ 2*M := by
    refine (hv i ω).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) two_pos.le)
    simpa only [abs_abs] using abs_mean_le W n (fun x => |f x|) (child Δ r ω i.val)
  refine ⟨∑ i, V i,?_,?_,?_,?_,?_⟩
  · intro b
    let _ : MeasurableSpace (Field 2) := information (core u)
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum _ fun i _ => hV i b
  · intro ω
    simp only [Finset.sum_apply]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => hz i ω
  · refine ⟨∑ _ : ↥(box r), 2*M, fun ω => ?_⟩
    exact (variation_sum V ω).trans (sum_le_sum fun i _ => h₁ i ω)
  · intro p hp
    let Y (i : ↥(box r)) (ω : Field 2) := 2*mean W n (fun x => |f x|) (child Δ r ω i.val)
    have hy (i) : MemLp (Y i) p μ.toMeasure :=
      ((mean_mem W n (fun x => |f x|) μ p).comp_measurePreserving
        (Mixture.preserving hμ r i.val)).const_smul (2:ℝ)
    refine (lpNorm_mono_real (memLp_finsetSum' univ fun i _ => hy i) ?_).trans ?_
    · intro ω
      rw [Real.norm_of_nonneg (variation_nonneg _ _),Finset.sum_apply]
      exact (variation_sum V ω).trans (sum_le_sum fun i _ => hv i ω)
    refine (lpNorm_sum_le (fun i _ => hy i) (by exact_mod_cast hp)).trans
      ((sum_le_sum fun i _ => child_jensen hμ hw f p hp i.val).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_coe,box_card,nsmul_eq_mul,Nat.cast_pow]
    norm_num [width]
    ring
  have H (i : ↥(box r)) : Measurable (fun ω => mean W n f (child Δ r ω i.val)) :=
    (mean_measurable W n f).comp (child_measurable Δ _ _)
  have hV' (i b) : Measurable (fun ω => V i ω b) :=
    (hV i b).mono (information_le _) le_rfl
  rw [← tiled_child,← Finset.sum_coe_sort (box r)
    (fun i => Orbit.step hj (translate hh i ((Hilbert.tests q).expand (box n) f)))]
  refine Report.sum hr H hV' fun i => ⟨2*M,fun ω => ⟨?_,h₁ i ω⟩⟩
  exact (abs_mean_le W n f _).trans (le_mul_of_one_le_left
    (sum_nonneg fun _ _ => abs_nonneg _) one_le_two)

end Overlap
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
