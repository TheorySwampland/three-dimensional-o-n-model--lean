module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Length
public import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-! Use one filter of paired indices for every permitted choice
of row. Thus the loss in the small-test argument precedes the
choice of that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Meet
open Weight (actual)
open scoped Classical Topology

variable {R S : ℕ → ℕ} {J w a : ℕ → ℝ} {l g : Filter ℕ}

def sections (l : Filter ℕ) (w J : ℕ → ℝ) : Filter ℕ :=
  ⨆ i : ℕ → ℤ, l.map (fun s => Nat.pairEquiv (s,Row.index w J s (i s)))

def base (k : ℕ) := (Nat.pairEquiv.symm k).1
def row (k : ℕ) := (Nat.pairEquiv.symm k).2
def length (a : ℕ → ℝ) (s : ℕ) := ⌈window a s⌉₊

theorem sections_iff {P : ℕ → ℕ → Prop} :
    (∀ᶠ k in sections l w J, P (base k) (row k)) ↔
      ∀ i : ℕ → ℤ, ∀ᶠ s in l, P s (Row.index w J s (i s)) := by
  simp only [sections,eventually_iSup,eventually_map,base,row,Equiv.symm_apply_apply]

theorem sections_move (hw : PositiveScale g w) (hj : Common g w J) (hl : l ≤ g) :
    Tendsto row (sections l w J) g := by
  refine tendsto_iff_forall_eventually_mem.mpr fun U hU =>
    (sections_iff (P := fun _ k => k ∈ U)).mpr fun i => ?_
  exact (Row.index_limit hw hj hl i).eventually hU

theorem length_top (ha : PositiveScale l a) : Tendsto (length a) l atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [ha.window_top.eventually_ge_atTop (n:ℝ)] with s hs
  exact Nat.cast_le.mp (hs.trans (Nat.le_ceil _))

theorem length_bound (ha : PositiveScale l a) :
    ∀ᶠ s in l, (length a s:ℝ) ≤ 2*window a s := by
  filter_upwards [ha.large] with s hs
  have hh : (length a s:ℝ) < window a s+1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans hs)
  linarith only [hs,hh]

theorem sections_top (ha : PositiveScale l a) :
    Tendsto (fun k => length a (base k)) (sections l w J) atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  exact (sections_iff (P := fun s _ => n ≤ length a s)).mpr
    fun _ => (length_top ha).eventually_ge_atTop n

theorem sections_room (ha : PositiveScale l a) (hl : l ≤ g)
    (ho : window a =O[l] fun s => (actual w J s:ℝ)) (h : Room g w J R) :
    (fun k => (length a (base k):ℝ)) =o[sections l w J] fun k => (R (row k):ℝ) := by
  have ht : (fun s => (length a s:ℝ)) =O[l] window a := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [ha.large,length_bound ha] with s hs he
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (zero_le_one.trans hs)]
    exact he
  refine IsLittleO.of_bound fun c hc => ?_
  exact (sections_iff (P := fun s j => ‖(length a s:ℝ)‖ ≤ c*‖(R j:ℝ)‖)).mpr fun i =>
    ((ht.trans ho).trans_isLittleO ((h i).mono hl)).bound hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
