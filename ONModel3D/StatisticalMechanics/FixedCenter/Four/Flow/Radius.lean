module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Angular
import Mathlib.Tactic

/-! Parameter-dependent regularity of the translated complex radius and
its unit direction in the open set of nonzero radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Filter
open Leaf (Side)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

abbrev Event (N : ℕ+) (V E : Type) := Base N V E × ℝ × Space E

def Inside (p : Event N V E) :=
  0 < p.2.1 ∧ Leaf.Pos (G.T p.1 p.2.1 p.2.2 true)

theorem continuous_part (l : Fin 2) : Continuous (fun z => part z l) := by
  unfold part
  split <;> fun_prop

theorem part_div (z : ℂ) (r : ℝ) (l : Fin 2) : part (z / (r:ℂ)) l = part z l / r := by
  unfold part
  split
  · exact Complex.div_ofReal_re _ _
  exact Complex.div_ofReal_im _ _

theorem part_Z (q : Base N V E) (s : ℝ) (x : Space E) (i : Side E) (l : Fin 2) :
    part (G.Z q s x (i,true)) l =
      part 1 l + s * part (G.drift q (i,true)) l + x ((i,true),l) := by
  fin_cases l <;> simp [part, Graph.Z, point]

theorem continuous_amp : Continuous (fun q => G.amp q true) :=
  continuous_pi fun i => ((continuous_apply (i,true)).comp G.continuous_drift).norm

theorem amp_nonneg (q : Base N V E) : 0 ≤ G.amp q true :=
  fun _ => norm_nonneg _

variable [Fintype E]

theorem regular_time (p : Event N V E) : RegularAt (fun _ z => z.1) p :=
  RegularAt.of_fixed contDiff_fst p

theorem regular_Z (p : Event N V E) (i : Side E) (l : Fin 2) :
    RegularAt (fun q z => part (G.Z q z.1 z.2 (i,true)) l) p := by
  simp_rw [part_Z]
  have hd := (continuous_part l).comp ((continuous_apply (i,true)).comp G.continuous_drift)
  have hx : ContDiff ℝ 1 (fun z : ℝ × Space E => z.2 ((i,true),l)) := by fun_prop
  exact ((RegularAt.const _ p).add ((regular_time p).mul
    (RegularAt.parameter hd p))).add (RegularAt.of_fixed hx p)

omit [Fintype E] in
theorem T_eq (q : Base N V E) (s : ℝ) (x : Space E) (i : Side E) :
    let z := G.Z q s x (i,true)
    G.T q s x true i = Real.sqrt (part z 0 * part z 0 + part z 1 * part z 1) :=
  Complex.norm_def _

variable {G} {p : Event N V E}

namespace Inside

theorem radius (h : Inside G p) (i : Side E) :
    RegularAt (fun q z => G.T q z.1 z.2 true i) p := by
  have h₁ := regular_Z G p i 0
  have h₂ := regular_Z G p i 1
  have hh := h.2 i
  simp_rw [T_eq] at hh ⊢
  exact ((h₁.mul h₁).add (h₂.mul h₂)).sqrt (Real.sqrt_pos.mp hh)

theorem direction (h : Inside G p) (i : Side E) (l : Fin 2) :
    RegularAt (fun q z => part (unit G q z.1 z.2 i) l) p := by
  simp_rw [unit, part_div]
  exact (regular_Z G p i l).div (h.radius i) (h.2 i).ne'

theorem nearby (h : Inside G p) : ∀ᶠ z in 𝓝 p, Inside G z :=
  ((regular_time p).cont.eventually (lt_mem_nhds h.1)).and
    (eventually_all.mpr fun i => (h.radius i).cont.eventually (lt_mem_nhds (h.2 i)))

end Inside

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
