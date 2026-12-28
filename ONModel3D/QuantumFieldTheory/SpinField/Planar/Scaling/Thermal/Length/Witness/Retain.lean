module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Retain

/-! At least half the hit mass of a violating field test can be
retained with arbitrarily small relative loss as the cost grows.
The final cutoff is imposed on the original physical response after
the ghost has been deleted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open Filter Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Packing (density density_pos)
open Weak.Loss (kept damage)
open scoped ENNReal Topology

variable {β : Band} {A : ℝ} {N L i : ℕ} (w : Witness β A N L i)

abbrev base (_w : Witness β A N L i) := freeGraph (in_band β.property).1.le (box N)

abbrev graph := Source.added w.base w.b

abbrev window (_w : Witness β A N L i) := box (3*2^i)

abbrev sample := place N w.z

abbrev large (t : ℝ) :=
  Weak.reach w.graph (Source.table w.q t) (some w.a) none (Source.physical (cube w.z (2^i)))

abbrev remaining (t : ℝ) :=
  kept w.graph (Source.table w.q t) (some w.a) none (Source.physical (cube w.z (2^i)))
    (fun r => damage w.base w.q w.window w.sample (r ∘ some))
    (3 * density β i / A * (w.window.card : ℝ)^2)

theorem sample_mem (hL : 3 ≤ L) (x : Site) (hx : x ∈ w.window) :
    cube w.z (3*2^i) (w.sample x) := by
  have hu (v : Site) (hv : v ∈ box (3*2^i)) :=
    w.clear.room v (Cut.box_subset (Nat.mul_le_mul_right _ hL) hv)
  rw [sample,cube,place_eq hu x hx,add_sub_cancel_left]
  exact hx

theorem card_pos : 0 < (w.window.card:ℝ) := by
  rw [window,Pressure.box_card]
  positivity

abbrev spent (t : ℝ) :=
  damage w.graph (Source.table w.q t) w.window (some ∘ w.sample)

variable {t f : ℝ}

theorem erase (hA : 0 < A) (ht : 0 < t) (hf : 0 < f)
    (hu : f ≤ Real.sqrt (density β i / A) * Real.sqrt t)
    (hm : ∀ v ∈ w.window, response w.graph (Source.table w.q t) (some (w.sample v)) none ≤ f) :
    kept w.graph (Source.table w.q t) (some w.a) none (Source.physical (cube w.z (2^i)))
      (w.spent t) (2 * density β i / A * (w.window.card:ℝ)^2) ≤ w.remaining t := by
  have hq := Source.table_nonneg w.clear.nonneg ht.le
  have hd := density_pos (in_band β.property) i
  have hcap : f^2 / t ≤ density β i / A := by
    rw [div_le_iff₀ ht]
    refine (pow_le_pow_left₀ hf.le hu 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt ht.le]
  unfold remaining kept
  refine tsum_le_tsum fun p => mul_le_mul_right (arrival_mono _ hq ?_) _
  intro r hr hR he
  have he' : r 0 none = t := he none (fun h => p.property.2.1 none h rfl)
  split
  · next hl =>
    rw [mul_comm] at hl
    have hb := Weak.Loss.physical_remove w.base {w.b} (zero_le_one : (0:ℝ) ≤ 1)
      w.window w.sample hq (show 0 < Source.table w.q t none from ht) hr hR he'
      (Finset.Subset.refl _) w.card_pos hm hl
    change damage w.base w.q w.window w.sample (r 0 ∘ some) / (w.window.card:ℝ)^2 ≤
      2 * density β i / A + f^2/t at hb
    have hu' : damage w.base w.q w.window w.sample (r 0 ∘ some) ≤
        3 * density β i / A * (w.window.card:ℝ)^2 := by
      rw [← div_le_iff₀ (sq_pos_of_pos w.card_pos)]
      exact hb.trans ((add_le_add le_rfl hcap).trans_eq (by ring))
    rw [ite_eq_left hu']
  · exact zero_le

theorem retain (hL : 3 ≤ L) (hA : 0 < A) (ht : 0 < t) (hf : 0 < f)
    (hu : f ≤ Real.sqrt (density β i / A) * Real.sqrt t)
    (hm : ∀ x, cube w.z (3*2^i) x → response w.graph (Source.table w.q t) (some x) none ≤ f)
    (hs : A * Linear.mean (in_band β.property).1.le w.q w.a w.z (3*2^i) * f <
      (w.large t).toReal * density β i) :
    (w.large t).toReal ≤ 2 * (w.remaining t).toReal := by
  have hq := Source.table_nonneg w.clear.nonneg ht.le
  have hd := density_pos (in_band β.property) i
  have hb : ¬ Source.physical (cube w.z (2^i)) (none : Option ↥(box N)) := fun h => h
  have hv (x : Site) (hx : x ∈ w.window) := hm _ (w.sample_mem hL x hx)
  have hε : 0 < 2 * density β i / A := by positivity
  refine le_trans (Weak.Loss.retained w.base {w.b} (zero_le_one : (0:ℝ) ≤ 1) hq w.a hb
    w.window w.sample w.card_pos hε hv ?_) ?_
  · change 2 * (f * Linear.mean (in_band β.property).1.le w.q w.a w.z (3*2^i)) ≤
      2 * density β i / A * (w.large t).toReal
    rw [div_mul_eq_mul_div,le_div_iff₀ hA]
    linarith only [hs]
  · have hfin : w.remaining t ≠ ⊤ := ne_top_of_le_ne_top (Weak.reach_finite w.graph hq)
      (Weak.Loss.kept_le _ hq _ hb _ _)
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (w.erase hA ht hf hu hv)) zero_le_two

theorem retained (hL : 3 ≤ L) (hA : 0 < A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ f > (0:ℝ), f ≤ Real.sqrt (density β i / A) * Real.sqrt t ∧
      (∀ x, cube w.z (3*2^i) x → response w.graph (Source.table w.q t) (some x) none ≤ f) ∧
      A * Linear.mean (in_band β.property).1.le w.q w.a w.z (3*2^i) * f <
        2 * (w.remaining t).toReal * density β i := by
  have hd := density_pos (in_band β.property) i
  filter_upwards [w.field (Real.sqrt_pos_of_pos (div_pos hd hA)),self_mem_nhdsWithin]
    with t he ht
  obtain ⟨f,hf,hu,hm,hs⟩ := he
  exact ⟨f,hf,hu,hm,hs.trans_le (mul_le_mul_of_nonneg_right
    (w.retain hL hA ht hf hu hm hs) hd.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
