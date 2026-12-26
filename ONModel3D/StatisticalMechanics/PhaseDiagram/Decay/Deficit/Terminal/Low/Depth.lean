module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Subspace
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Cell

/-! The forward gap, the layer width and the number of common translations available
before a table reaches the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset

variable {A w s u : ℝ} {r R : ℕ} {p t : ℤ}

/-- The depth reserved for translating the table towards its mirror. -/
def depth (A : ℝ) (R r : ℕ) : ℕ := max 1 ⌈gap A R r / 64⌉₊

theorem depth_one (A : ℝ) (R r : ℕ) : 1 ≤ depth A R r := le_max_left _ _

theorem gap_le (hA : 0 ≤ A) (hr : 1 ≤ r) : gap A R r ≤ R := by
  rw [gap]
  split
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hr) (by linarith))
  · exact Nat.cast_nonneg _

theorem depth_bounds : gap A R r / 64 ≤ depth A R r ∧
    (depth A R r:ℝ) ≤ gap A R r / 64 + 1 := by
  have h := gap_nonneg A R r
  rw [depth,Nat.cast_max,Nat.cast_one]
  exact ⟨(Nat.le_ceil _).trans (le_max_right _ _),max_le (by linarith)
    (Nat.ceil_lt_add_one (by linarith)).le⟩

theorem depth_le (hA : 0 ≤ A) (hr : 1 ≤ r) (hR : 1 ≤ R) : depth A R r ≤ R :=
  max_le hR (Nat.ceil_le.mpr (by linarith [gap_le (R := R) hA hr,Nat.cast_nonneg (α := ℝ) R]))

theorem depth_ratio (hA : 0 ≤ A) (hr : 1 ≤ r) :
    (R:ℝ)/depth A R r ≤ 64 * (r:ℝ)^(A+1) := by
  have hd : (0:ℝ) < depth A R r := Nat.cast_pos.mpr (depth_one _ _ _)
  rw [div_le_iff₀ hd]
  by_cases h : r < lastOrder A R
  · have he := depth_bounds (A := A) (R := R) (r := r) |>.1
    rw [gap,ite_eq_left h,Real.rpow_neg (Nat.cast_nonneg r),← div_eq_mul_inv]
      at he
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
    have hr₀ := Real.rpow_pos_of_pos hr' (A+1)
    field_simp at he
    linarith
  · have hd' : (1:ℝ) ≤ depth A R r := by exact_mod_cast depth_one _ _ _
    exact (last_ge hA (le_of_not_gt h)).trans
      (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 64))
        (le_mul_of_one_le_right (by positivity) hd'))

/-- Slots remain in the enlarged front when moved back by fewer than depth sites. -/
theorem depth_shift {x : Site}
    (hgap : (p:ℝ) + gap A R r/16 ≤ x 0) (hfront : p < x 0)
    {d : ℕ} (hd : d < depth A R r) :
    p + depth A R r ≤ x 0 - d := by
  have h₁ : (depth A R r:ℝ) ≤ gap A R r / 64 + 1 := depth_bounds.2
  have h₂ : (p:ℝ) + 4 * (depth A R r:ℝ) ≤ x 0 + 4 := by linarith
  have h₃ : p + 4 * (depth A R r:ℤ) ≤ x 0 + 4 := by exact_mod_cast h₂
  omega

theorem plane_min (hA : 0 ≤ A) (hr : 1 ≤ r) (hp : Possible (slab s w R) A R r p) :
    -(R:ℝ)/4 - 2 ≤ p := by
  obtain ⟨x,_,_,hx⟩ := hp
  have hx₀ : (0:ℝ) < x.val 0 := by exact_mod_cast (mem_slab.mp x.property).2.1
  linarith [gap_le (R := R) hA hr]

theorem slab_front (hA : 0 ≤ A) (hr : 1 ≤ r) (hw : w ≤ 1/8) (hR : 16 ≤ R)
    (hp : Possible (slab s w R) A R r p) (x : ↥(slab s w R)) :
    x.val 0 ≤ p + R/2 ∧ |x.val 1| ≤ R ∧ |x.val 2| ≤ R := by
  have hx := mem_slab.mp x.property
  have h₀ := plane_min hA hr hp
  have h₁ : (x.val 0:ℝ) ≤ w * R := hx.2.2.1
  have h₂ : 2 * x.val 0 ≤ 2*p + (R:ℤ) := by
    have h₃ : (16:ℝ) ≤ R := by exact_mod_cast hR
    have h₄ := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) R)
    exact_mod_cast (show 2*(x.val 0:ℝ) ≤ 2*p + (R:ℝ) by linarith)
  exact ⟨by omega,abs_le.mpr (hx.1 1),abs_le.mpr (hx.1 2)⟩

/-- The actual sites with the gap from this mirror. -/
def ahead (S : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) : Finset Site :=
  S.filter fun x => (p:ℝ) + gap A R r/16 ≤ x 0 ∧ (r < lastOrder A R → p < x 0)

theorem ahead_front (hA : 0 ≤ A) (hr : 1 ≤ r) (hw : w ≤ 1/8) (hR : 16 ≤ R)
    (hp : Possible (slab s w R) A R r p) (h : r < lastOrder A R)
    {x : Site} (hx : x ∈ ahead (slab s w R) A R r p) {d : ℕ} (hd : d < depth A R r) :
    slide (-d) x ∈ front₀ p (depth A R r) R R := by
  obtain ⟨hx,hgap,hfront⟩ := mem_filter.mp hx
  have hl := depth_shift hgap (hfront h) hd
  have hu := slab_front hA hr hw hR hp ⟨x,hx⟩
  dsimp only at hu
  simp only [mem_front₀,slide,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  omega

/-- The integer levels represented in the marked interval. -/
def levels (t : ℤ) (u : ℝ) (R : ℕ) : Finset ℤ := Ioc t (t + ⌊u*R⌋)

theorem level_mem {x : ℤ} (hx : t < x) (hx' : (x:ℝ) ≤ t + u * R) :
    x ∈ levels t u R := mem_Ioc.mpr ⟨hx,by
  have h : x - t ≤ ⌊u*R⌋ := Int.le_floor.mpr (by rw [Int.cast_sub]; linarith)
  omega⟩

theorem card_levels (hu : 0 ≤ u) : (#(levels t u R) : ℝ) ≤ u * R := by
  have h := Int.floor_nonneg.mpr (by positivity : 0 ≤ u * R)
  rw [levels,Int.card_Ioc,add_sub_cancel_left]
  have he : ((⌊u*R⌋.toNat:ℕ):ℝ) = ((⌊u*R⌋:ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
  rw [he]
  exact Int.floor_le _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
