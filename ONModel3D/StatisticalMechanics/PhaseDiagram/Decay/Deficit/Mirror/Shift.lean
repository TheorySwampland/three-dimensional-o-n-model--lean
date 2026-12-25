module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Line
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Gram

/-! Basic consequences of the layer and translation hypotheses, deficit-mirror.md, L2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {p : ℤ} {K k g W R B : ℕ} {b ε : ℝ} {a : ℤ → ℝ}
  {o : Fin B → Site} {S : Fin B → Finset Site} {w d : Fin B → ℕ}
  {E : Fin B → Site → Site → ℝ}

theorem Shift.one_le (h : Shift K b a) : 1 ≤ b := by
  have h₀ : (0:ℤ) ∈ Icc (-(K:ℤ)) K := mem_Icc.2 (by omega)
  simpa only [h.zero, abs_one] using
    (single_le_sum (fun m _ => abs_nonneg (a m)) h₀).trans h.bound

theorem Shift.sum_zero (h : Shift K b a) (hk : 0 < K) :
    ∑ m ∈ Icc (-(K:ℤ)) K, a m = 0 := by simpa using h.kill 0 hk

theorem Low.identity (o : Site) (k : ℕ) (hb : 1 ≤ b) :
    Low o 1 k b (fun x y => if x = y then 1 else 0) := by
  refine ⟨le_rfl, fun x y h => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x e _ => ?_⟩
  · by_cases he : x = y
    · exact mem_cell_symm (by simp [cell_one, he])
    · exact absurd (ite_eq_right he) h
  · simp only [Nat.cast_one, one_pow, div_one]
    split
    · simpa
    · rw [abs_zero]
      exact zero_le_one.trans hb
  · by_cases h : x = y <;> simp [h, Ne.symm]
  · simp only [cell_one, sum_singleton, ite_true, one_mul]
  · simp only [cell_one, sum_singleton, ite_true, one_mul]

theorem Layers.projection (h : Layers p g W R k ε b o S w d E) (hb : 1 ≤ b) (l : Fin B) :
    Low (o l) (d l) k b (E l) := by
  rcases h.low l with h' | ⟨hd, he⟩
  · exact h'
  · rw [hd, he]
    exact Low.identity _ _ hb

namespace Mirror

/-- Translation along the mirror normal. -/
def axis (u : ℤ) : Site := ![u,0,0]

theorem slide_eq (u : ℤ) (x : Site) : slide u x = x + axis u := by
  funext c
  fin_cases c <;> simp [slide, axis]

theorem slide_zero (x : Site) : slide 0 x = x := by
  funext c
  fin_cases c <;> simp [slide]

theorem axis_smul (m u : ℤ) : m • axis u = axis (u * m) := by
  funext c
  fin_cases c <;> simp [axis, mul_comm]

theorem reflect_twice (p : ℤ) (x : Site) : reflect p (reflect p x) = x := by
  funext c
  fin_cases c <;> simp [reflect]

theorem reflect_slide (p u : ℤ) (x : Site) : reflect p (slide u x) = slide (-u) (reflect p x) := by
  funext c
  fin_cases c <;> simp [reflect, slide]
  ring

theorem node_axis_mem (w : ℕ) {m : ℤ} (hm : m ∈ Icc (-(K:ℤ)) K) :
    m • axis (8 * w) ∈ Table.Smooth.box (8 * w * K) := by
  have hm' := abs_le.2 (mem_Icc.1 hm)
  rw [axis_smul]
  refine Cumulant.Model.mem_box.2 fun c => ?_
  fin_cases c <;> simp [axis] <;> try positivity
  exact mul_le_mul_of_nonneg_left hm' (by positivity)

/-- The actual common shifts of a coarse label give an admissible signed insertion. -/
def coarseWeight (K w : ℕ) (a : ℤ → ℝ) : Site → ℝ :=
  lineWeight (Icc (-(K:ℤ)) K) id a 0 (axis (8 * w))

theorem coarse_cancels (h : Shift K b a) (w : ℕ) :
    Source.Cancels (8 * w * K) K b (coarseWeight K w a) := by
  exact line_cancel (fun _ hm => node_axis_mem w hm) (by simpa using h.bound)
    (fun e he => by simpa using h.kill e he)

theorem moved_coarse {N : ℕ+} (w : ℕ) (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    Source.moved (8*w*K) (coarseWeight K w a) F σ =
      ∑ m ∈ Icc (-(K:ℤ)) K, a m * F (Cumulant.Model.move (axis (8*w*m)) σ) := by
  rw [coarseWeight, moved_line (t := id) (fun _ hm => node_axis_mem w hm)]
  simp only [zero_mul, zero_add, id_eq, axis_smul]

end Mirror

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
