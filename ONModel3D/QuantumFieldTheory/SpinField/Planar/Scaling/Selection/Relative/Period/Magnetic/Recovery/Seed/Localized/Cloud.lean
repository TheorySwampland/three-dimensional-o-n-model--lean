module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Geometry
import Mathlib.Tactic.Linarith

/-! A separated exterior cloud admits a fixed enlargement of every probe and a smaller common scale for the whole observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Slot (scale scale_val)
open Current.Multiple (norm_le_radius radius_le_norm)

variable {κ : Type} (F : Network.Flow.Frame κ) {q : ℝ} {k : ℕ}

def exteriorWord (x : Fin k → Point 2) (c : Fin k → Fin 2) (d : Spacing) : Family :=
  ⟨k,fun i => Sum.inl (x i,d,c i)⟩

theorem exteriorWord_plain (x : Fin k → Point 2) (c : Fin k → Fin 2) (d : Spacing) :
    Plain (exteriorWord x c d) := fun _ => rfl

def orbitUnit (j : ℕ) := scale F j * F.ends.unit

structure Spread (x : Fin k → Point 2) (j : ℕ) : Prop where
  gap : ∀ i, 1 + 2 * (scale F j).val < radius (x i)
  apart : ∀ i l, i ≠ l → 2 * (scale F j).val < ‖x i - x l‖

def Covers (q : ℝ) (x : Fin k → Point 2) (l : ℕ) :=
  ∀ i, (scale F l).val * (‖x i‖ + 1) < q

theorem fading : Tendsto (fun j => (scale F j).val) atTop (𝓝 0) := by
  simp_rw [scale_val,← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr F.ratio.property).le
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ F.period_gt F.long_pos))

theorem fits (x : Fin k → Point 2) (hq : 0 < q) :
    ∀ᶠ l in atTop, Covers F q x l := by
  refine eventually_all.mpr fun i => ?_
  have hh := (fading F).mul_const (‖x i‖ + 1)
  rw [zero_mul] at hh
  exact hh.eventually (gt_mem_nhds hq)

theorem spreads {x : Fin k → Point 2} (hx : Function.Injective x)
    (hr : ∀ i, 1 < radius (x i)) : ∀ᶠ j in atTop, Spread F x j := by
  have hh := (fading F).const_mul 2
  rw [mul_zero] at hh
  have ha : ∀ᶠ j in atTop, ∀ i, 1 + 2 * (scale F j).val < radius (x i) :=
    eventually_all.mpr fun i => (hh.const_add 1).eventually (gt_mem_nhds (by
      rw [add_zero]; exact hr i))
  have hb : ∀ᶠ j in atTop, ∀ i l, i ≠ l → 2 * (scale F j).val < ‖x i - x l‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    by_cases h : i = l
    · exact .of_forall fun _ hn => (hn h).elim
    exact (hh.eventually (gt_mem_nhds (norm_sub_pos_iff.mpr (hx.ne h)))).mono fun _ h _ => h
  exact (ha.and hb).mono fun j h => ⟨h.1,h.2⟩

variable {F} {j l : ℕ} {x : Fin k → Point 2} (hs : Spread F x j)
    {η : Wide} {γ : ℝ}

include hs

theorem Spread.centers (i : Fin k) : 1/2 + (scale F j).val < ‖x i‖ := by
  linarith only [hs.gap i,radius_le_norm (x i)]

theorem Spread.origin :
    Function.Injective (Letter.Period.Magnetic.Short.origin x) := by
  have ht : 0 < (scale F j).val := (scale F j).property
  refine Fin.cons_injective_iff.mpr ⟨?_,fun i l he => ?_⟩
  · rintro ⟨i,hi⟩
    have hh := hs.centers i
    rw [hi,norm_zero] at hh
    linarith only [ht,hh]
  by_contra h
  have hh := hs.apart i l h
  rw [he,sub_self,norm_zero] at hh
  linarith only [ht,hh]

theorem Spread.remote (h : Slot.Room F q η γ) (p : Slot.Placement F q) (c : Fin k → Fin 2) :
    Book.Remote F (exteriorWord x c (orbitUnit F j)) := by
  have ht : F.protect * (orbitUnit F j).val < (scale F j).val := by
    change F.protect * ((scale F j).val * F.ends.unit.val) < _
    rw [mul_left_comm]
    exact mul_lt_of_lt_one_right (scale F j).property (by linarith only [h.fit.tiny])
  constructor
  · intro i l hi
    left
    change F.protect * (orbitUnit F j).val + F.protect * (orbitUnit F j).val <
      radius (x i-x l)
    exact lt_of_lt_of_le (by linarith only [ht,hs.apart i l hi]) (norm_le_radius _)
  · obtain ⟨a,ha⟩ := p.lattice
    intro i
    refine Slot.tuned_of_power F (p := -((F.long*j:ℕ):ℤ) + a) ?_
    change (scale F j).val * F.ends.unit.val = _
    rw [Slot.scale_lattice,ha,zpow_add₀ F.period_pos.ne']
  intro i
  left
  change 1 + F.protect * (orbitUnit F j).val < radius (x i)
  exact lt_trans (by linarith only [ht,show 0 < (scale F j).val from (scale F j).property]) (hs.gap i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
