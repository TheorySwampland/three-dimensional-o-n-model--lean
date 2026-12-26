module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Basic
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Mesh
import Mathlib.Tactic

/-! The output after resampling is supported on bounded centers and paths.
Counts are only required on the retained edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}

theorem keep_one (hR : 0 < R) (he : Eligible C K n ω.1 e)
    (hw : ∀ i : Index E, i.1.1.1 = e → Mesh.maximum ω.2 i ≤ R/2) :
    keep C K R n ω e = 1 := by
  rw [keep,ite_eq_left he]
  exact Clip.weight_eq_one hR (fun i hi => hw i (by simpa only [Fill.mem_indices,
    mem_singleton] using hi))

theorem path_of_keep (hR : 0 < R) {i : Index E}
    (h : keep C K R n ω i.1.1.1 ≠ 0) : Mesh.maximum ω.2 i < R := by
  have he := eligible_of_keep h
  rw [keep,ite_eq_left he] at h
  exact (Clip.weight_pos_iff hR _ _).mp ((Clip.weight_nonneg _ _ _).lt_of_ne h.symm)
    i (by simp)

theorem path_of_fill {G : Graph N V E} (hR : 0 < R)
    (hw : Fill.worldWeight G Δ C R I y ≠ 0) {i : Index E} (hi : i.1.1.1 ∈ I) :
    Mesh.maximum y.2 i < R := by
  have hu : Clip.weight R (Fill.indices I) y.2 ≠ 0 := fun h =>
    hw (by simp only [Fill.worldWeight,Clip.normalized,h,zero_div,mul_zero])
  exact (Clip.weight_pos_iff hR _ _).mp ((Clip.weight_nonneg _ _ _).lt_of_ne hu.symm)
    i ((Fill.mem_indices i).mpr hi)

variable [Fintype E] [DecidableEq E]

theorem count_of_prob (h : prob C K R n ω I ≠ 0) {i : Side E} (hi : i.1 ∉ I) :
    (Arrow.total n i : ℝ) ≤ K :=
  (eligible_of_keep (keep_ne_zero h hi)).2 i.2

theorem path_of_prob (hR : 0 < R) (h : prob C K R n ω I ≠ 0)
    {i : Index E} (hi : i.1.1.1 ∉ I) : Mesh.maximum ω.2 i < R :=
  path_of_keep hR (keep_ne_zero h hi)

variable [DecidableEq V]

omit [Fintype E] in
theorem column_replace (G : Graph N V E) (I : Finset E) (x y : World N V E m) (i : Index E) :
    Clip.column (Fill.replaceWorld G I x y).2 i =
      if i.1.1.1 ∈ I then Clip.column y.2 i else Clip.column x.2 i := by
  funext j u
  by_cases hi : i.1.1.1 ∈ I <;> simp [Clip.column,Fill.replaceWorld,hi]

theorem good_replace (G : Graph N V E) (hR : 0 < R)
    (hp : prob C K R n x I ≠ 0) (hw : Fill.worldWeight G Δ C R I y ≠ 0) :
    Good C R (Fill.replaceWorld G I x y) := by
  constructor
  · intro a
    change ‖(Fill.centers I).piecewise y.1.2 x.1.2 a‖ ≤ C
    by_cases ha : a.1 ∈ I
    · rw [piecewise_eq_of_mem _ _ _ ((Fill.mem_centers _).mpr ha)]
      exact Fill.weight_support (left_ne_zero_of_mul hw) ha
    rw [piecewise_eq_of_notMem _ _ _ (mt (Fill.mem_centers _).mp ha)]
    exact keep_of_prob hp a.1 ha a.2
  intro i
  rw [← Clip.max_column,column_replace]
  by_cases hi : i.1.1.1 ∈ I
  · rw [ite_eq_left hi,Clip.max_column]
    exact (path_of_fill hR hw hi).le
  rw [ite_eq_right hi,Clip.max_column]
  exact (path_of_prob hR hp hi).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
