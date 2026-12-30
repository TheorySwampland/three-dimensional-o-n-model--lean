module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Level
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The bounds of the change between adjacent nets control the readings by
separated outer words. The error is summable over the levels and holds for
every law of the family, every pair of nets and every word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Contact (innerRadius)
open Stress (position)
open Read (Apart entry_bound prediction_state)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {U q γ ρ η c C : ℝ}

theorem change_entry (h : d.Changes S K U q γ) (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/8) :
    ∃ (B : ℝ) (e : ℕ → ℝ), 0 ≤ B ∧ (∀ j, 0 ≤ e j) ∧ Summable e ∧
      ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
        Realization S b a z Q → ∀ᶠ k in atTop, ∀ (s : ℕ → ℝ) (n m : ℕ),
          Adjacent s n m → s n = fraction j → meshRadius (a k) ≤ n → n ≤ 2 * meshRadius (a k) →
          ∀ (i t : Fin 3) (N : ℕ) (l : Fin N → Fin 2) (w : Fin N → Site),
            Apart ρ (position (a k) ∘ w) →
            |entry (b k) (z k) (d.cell (b k) m (s m) i t) l w -
              entry (b k) (z k) (d.cell (b k) n (s n) i t) l w| ≤
                B^N * ((a k).val^3 * e j) := by
  obtain ⟨B,hB,hent⟩ := entry_bound hg hη hc hC hρ (by linarith)
  obtain ⟨D,hD,hst⟩ := prediction_state
  refine ⟨B,fun j => D*96 * d.loss U q γ ρ j,hB,
    fun j => mul_nonneg (by linarith) (d.loss_nonneg hU hρ j),(d.loss_summable hγ).mul_left _,?_⟩
  have hz := (((fraction_bound.tendsto_width_ratio d.A).comp
    (tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id : Tendsto
        (fun j : ℕ => j+1) atTop atTop)).const_mul
      (40000*2))
  rw [mul_zero] at hz
  filter_upwards [h,hz.eventually_le_const hρ] with j hj hsmall
  have hsmall' : 40000 * (fraction j * d.trim (j+1)) ≤ ρ := by
    have he : fraction j = 2 * fraction (j+1) := by rw [fraction_succ]; ring
    rw [he]
    refine le_trans (le_of_eq ?_) hsmall
    change _ = 40000*2 * (fraction (j+1) * d.trim (j+1))
    ring
  intro Q hQ b a z hr
  have hd : Tendsto (fun k => (a k).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr.fine,Eventually.of_forall fun k => (a k).property⟩)
  have hpos : 0 < fraction j * d.trim (j+1) :=
    mul_pos (fraction_pos j) (zero_lt_one.trans_le (d.trim_one _))
  filter_upwards [hj Q hQ b a z hr,hent Q b a z hr,hd.eventually_ge_atTop (2/ρ),
    (hd.atTop_mul_const hpos).eventually_ge_atTop 1,
    Tendsto.eventually_le_const zero_lt_one hr.fine] with k hk hen hbig hone ha₁
  intro s n m hs hsj hn hn' i t N l w hw
  have ha : 0 < (a k).val := (a k).property
  let L := ⌊ρ * (a k).val⁻¹⌋₊
  have hL₁ : (L:ℝ) ≤ ρ * (a k).val⁻¹ := Nat.floor_le (by positivity)
  have hL₂ : ρ * (a k).val⁻¹ < L+1 := Nat.lt_floor_add_one _
  have htwo : 2 ≤ ρ * (a k).val⁻¹ := by
    rwa [div_le_iff₀ hρ,mul_comm] at hbig
  have hLh : ρ * (a k).val⁻¹ ≤ 2*L := by linarith
  have hLi : L ≤ innerRadius (a k) 1 := by
    refine Nat.floor_mono ?_
    rw [one_div,mul_inv]
    exact mul_le_mul_of_nonneg_right (hρ'.trans_eq (one_div 8)) (inv_nonneg.mpr ha.le)
  obtain ⟨hwide,hnum⟩ := d.change_numbers hs hsj hn hn' ha₁ hρ hone hLh hU hq hγ hsmall'
  have hnpos := hs.positive
  have hmpos := hnpos.trans_le hs.le
  have hsn := hs.fine.trans_le hs.decrease
  have hsm := hs.decrease.trans hs.coarse
  obtain ⟨hX,hY⟩ := d.scalar_support hs (b k) .diagonal
  have hE : 1 ≤ reportRadius s 204 d.A m := by
    refine Nat.ceil_pos.mpr (mul_pos (mul_pos (by norm_num) (mul_pos
        (Nat.cast_pos.mpr hmpos) hs.fine)) ?_)
    exact zero_lt_one.trans_le (Mesh.depth_one d.hA hs.fine hsm)
  rw [breadth] at hwide
  have hLpos : 1 ≤ L := by omega
  have hV := d.cell_local (b k) hmpos hs.fine hsm i t
  have hW := d.cell_local (b k) hnpos hsn hs.coarse i t
  have hr₁ := d.reach_le hs.fine hsm
  have hr₂ := (d.reach_le hsn hs.coarse).trans (hs.radius_le d.hA (by norm_num : (0:ℝ) ≤ 204))
  have hdep : DependsOn (d.cell (b k) m (s m) i t - d.cell (b k) n (s n) i t)
      (box (L-1) : Set Site) := fun σ τ he => by
    rw [Pi.sub_apply,Pi.sub_apply,
      hV.support fun x hx => he x (Finset.mem_coe.mpr (Cut.box_subset (by omega) hx)),
      hW.support fun x hx => he x (Finset.mem_coe.mpr (Cut.box_subset (by omega) hx))]
  rw [entry_sub (b k) (z k) hV.continuous hW.continuous]
  have hcont := hV.continuous.sub hW.continuous
  have haL : (a k).val * ((L-1 : ℕ):ℝ) ≤ ρ := by
    have h₁ : ((L-1 : ℕ):ℝ) ≤ ρ * (a k).val⁻¹ :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hL₁
    refine (mul_le_mul_of_nonneg_left h₁ ha.le).trans_eq ?_
    rw [mul_left_comm,mul_inv_cancel₀ ha.ne',mul_one]
  refine (hen N l w hw (L-1) haL _ hcont hdep).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB _)
  refine (hst (b k) _ L hLpos hcont hdep).trans ?_
  have hten := Volume.tensor_prediction (b k) hLpos
    (X := d.scalar (b k) m (s m)) (Y := d.scalar (b k) n (s n))
    (fun p => ⟨(d.scalar_support hs (b k) p).1.1,(d.scalar_support hs (b k) p).1.2.mono
      (Finset.coe_subset.mpr (Cut.box_subset (by omega)))⟩)
    (fun p => ⟨(d.scalar_support hs (b k) p).2.1,(d.scalar_support hs (b k) p).2.2.mono
      (Finset.coe_subset.mpr (Cut.box_subset (by omega)))⟩)
    (fun p => (hk s n m hs hsj hn hn' p L (by rw [breadth]; exact hwide) hLi).trans hnum) i t
  refine (mul_le_mul_of_nonneg_left hten (by linarith)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
