module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Slab
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Nat.Find

/-! Interpolate across a band of thickened sections with edge increments
at most the inverse width, os/vector/bridge.md, lines 40–44 and 54–59,
and ising-ii/annulus/twist.md, lines 118–125. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

theorem exists_slab (k : Fin 3) (L : ℕ) (t : ℤ) (x : Site) :
    ∃ w, x ∈ slab k L t w := by
  let m := Finset.univ.sup (fun j => (x j).natAbs)
  refine ⟨(x k - t).natAbs + m, mem_slab.mpr ⟨abs_le.mpr (by omega), fun j _ => ?_⟩⟩
  have hj : (x j).natAbs ≤ m := Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ j)
  exact abs_le.mpr (by omega)

def depth (k : Fin 3) (L : ℕ) (t : ℤ) (x : Site) : ℕ :=
  Nat.find (exists_slab k L t x)

variable {k : Fin 3} {L s w : ℕ} {t : ℤ} {x : Site}

theorem depth_le_iff : depth k L t x ≤ w ↔ x ∈ slab k L t w :=
  ⟨fun h => slab_mono k L t h (Nat.find_spec (exists_slab k L t x)),
    fun hx => Nat.find_min' (exists_slab k L t x) hx⟩

private theorem depth_adjacent (k : Fin 3) (L : ℕ) (t : ℤ) (e : Site × Fin 3) :
    depth k L t e.1 ≤ depth k L t (target e) + 1 ∧
      depth k L t (target e) ≤ depth k L t e.1 + 1 := by
  have hx (y : Site) := depth_le_iff.mp (le_refl (depth k L t y))
  constructor
  · exact depth_le_iff.mpr (neighborhood_slab k L t _
      (endpoints_mem (e := e) (mem_incident.mpr (.inr (hx (target e))))).1)
  · exact depth_le_iff.mpr (neighborhood_slab k L t _
      (endpoints_mem (e := e) (mem_incident.mpr (.inl (hx e.1)))).2)

private theorem depth_sub_step (k : Fin 3) (L : ℕ) (t : ℤ) (s : ℕ) (e : Site × Fin 3) :
    |((depth k L t e.1 - s : ℕ) : ℝ) - ((depth k L t (target e) - s : ℕ) : ℝ)| ≤ 1 := by
  have h := depth_adjacent k L t e
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact_mod_cast (show depth k L t e.1 - s ≤ depth k L t (target e) - s + 1 ∧
    depth k L t (target e) - s ≤ depth k L t e.1 - s + 1 by omega)

theorem depth_step (k : Fin 3) (L : ℕ) (t : ℤ) (e : Site × Fin 3) :
    |(depth k L t e.1 : ℝ) - depth k L t (target e)| ≤ 1 := by
  simpa only [Nat.sub_zero] using depth_sub_step k L t 0 e

def ramp (k : Fin 3) (L : ℕ) (t : ℤ) (s w : ℕ) (x : Site) : ℝ :=
  max (1 - ((depth k L t x - s : ℕ) : ℝ) / w) 0

theorem ramp_one (_hw : 0 < w) (hx : x ∈ slab k L t s) : ramp k L t s w x = 1 := by
  simp [ramp, Nat.sub_eq_zero_of_le (depth_le_iff.mpr hx)]

theorem ramp_zero_of_le (hw : 0 < w) (hx : s + w ≤ depth k L t x) :
    ramp k L t s w x = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  rw [le_div_iff₀ (Nat.cast_pos.mpr hw), one_mul]
  exact_mod_cast (show w ≤ depth k L t x - s by omega)

theorem ramp_zero (hw : 0 < w) (hx : x ∉ slab k L t (s+w)) :
    ramp k L t s w x = 0 :=
  ramp_zero_of_le hw (lt_of_not_ge (mt depth_le_iff.mp hx)).le

theorem ramp_bounds (k : Fin 3) (L : ℕ) (t : ℤ) (s : ℕ) (hw : 0 < w) (x : Site) :
    0 ≤ ramp k L t s w x ∧ ramp k L t s w x ≤ 1 :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hw).le)) zero_le_one⟩

theorem ramp_step (k : Fin 3) (L : ℕ) (t : ℤ) (s : ℕ) (hw : 0 < w) (e : Site × Fin 3) :
    |ramp k L t s w e.1 - ramp k L t s w (target e)| ≤ 1 / (w : ℝ) := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have hw' : 0 < (w : ℝ) := Nat.cast_pos.mpr hw
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hw', abs_sub_comm]
  exact div_le_div_of_nonneg_right (depth_sub_step k L t s e) hw'.le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
