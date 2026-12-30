module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Grid
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Grid strips in the bounded chart are circular annuli. Label a
nonempty piece by any one of its points. Empty pieces are assigned
to an auxiliary point outside the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open Refined.Valuation (Strips Grid)

variable {a : ℝ} {D : ι → Set ℂ} {i j : ι}

def anchor (D : ι → Set ℂ) (i : ι) : ℂ := by
  classical
  exact if h : (D i).Nonempty then h.choose else 6

theorem anchor_mem (hi : (D i).Nonempty) : anchor D i ∈ D i := by
  unfold anchor
  rw [dite_eq_left hi]
  exact hi.choose_spec

theorem anchor_empty (hi : ¬ (D i).Nonempty) : anchor D i = 6 := by
  unfold anchor
  rw [dite_eq_right hi]

def label (D : ι → Set ℂ) (c : ℂ) (a : ℝ) (i : ι) :=
  ⌊dist (anchor D i) c / a⌋₊

variable [Fintype ι]

def strip (D : ι → Set ℂ) (c : ℂ) (a : ℝ) : Strips ι where
  last := Finset.univ.sup (label D c a)
  label := label D c a
  bounded i := Finset.le_sup (f := label D c a) (Finset.mem_univ i)

def grid (D : ι → Set ℂ) (a : ℝ) : Grid ι :=
  ⟨strip D 0 a,strip D 6 a,strip D (6*Complex.I) a⟩

theorem strip_bounds (D : ι → Set ℂ) (c : ℂ) (ha : 0 < a) (i : ι) :
    ((strip D c a).label i:ℝ)*a ≤ dist (anchor D i) c ∧
    dist (anchor D i) c < (((strip D c a).label i:ℝ)+1)*a :=
  ⟨(le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg dist_nonneg ha.le)),
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)⟩

theorem strip_gap (hf : Fine D r) (ha : 0 < a) (hr : 5*r ≤ a) (c : ℂ) :
    (strip D c a).gap (apart D (3*r)) := by
  intro i j h
  have he : ((strip D c a).label i : ℝ)+2 ≤ (strip D c a).label j := by
    exact_mod_cast (show (strip D c a).label i + 2 ≤ (strip D c a).label j by omega)
  refine ⟨fun hij => ?_,fun z hz w hw => ?_⟩
  · subst j
    omega
  have hi := hf i (anchor D i) (anchor_mem ⟨z,hz⟩) z hz
  have hj := hf j (anchor D j) (anchor_mem ⟨w,hw⟩) w hw
  linarith only [hi,hj,hr,mul_le_mul_of_nonneg_right he ha.le,
    (strip_bounds D c ha i).2,(strip_bounds D c ha j).1,
    dist_triangle (anchor D j) w c,dist_triangle w z c,dist_triangle z (anchor D i) c,
    dist_comm w z,dist_comm z (anchor D i)]

theorem strip_close (ha : 0 < a) {c : ℂ} (h : (strip D c a).close i j) :
    |dist (anchor D i) c - dist (anchor D j) c| ≤ 2*a := by
  have hi : ((strip D c a).label i:ℝ) ≤ (strip D c a).label j + (1:ℝ) := by exact_mod_cast h.1
  have hj : ((strip D c a).label j:ℝ) ≤ (strip D c a).label i + (1:ℝ) := by exact_mod_cast h.2
  obtain ⟨h₁,h₂⟩ := strip_bounds D c ha i
  obtain ⟨h₃,h₄⟩ := strip_bounds D c ha j
  exact abs_le.mpr ⟨by linarith only [h₄,h₁,mul_le_mul_of_nonneg_right hj ha.le],
    by linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hi ha.le]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
