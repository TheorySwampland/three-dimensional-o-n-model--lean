module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Gap
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Middle
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Pair
public import ONModel3D.StatisticalMechanics.LayerBridge.Update

/-! A retained square on a cube face, together with a finite slab
surrounding that square, os/vector/surface.md, lines 54–64. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain Prism Separation PhaseDiagram

variable {N : ℕ+} {k : Fin 3} {B : Finset Site} {β : ℝ} {r : ℕ} {t : ℤ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

structure Panel where
  k : Fin 3
  L : ℕ
  r : ℕ
  t : ℤ

namespace Panel

variable (P : Panel)

def base : Finset Site := face P.k P.L

def center : Finset Site := level P.k P.base (P.t+1+P.r)

def interior : Finset Site := column P.k P.base (P.t+1) (2*P.r)

def slab : Finset Site := column P.k P.base P.t (2*P.r+2)

def expense (β : ℝ) : ℝ :=
  12 * |β| * (wall P.k P.L (P.t+1) (2*P.r)).card

def row (σ : SpinConfiguration N) := rowAt P.k P.base (P.t+1+P.r) σ

def density (hβ : 0 ≤ β) (σ : SpinConfiguration N) (x : Pattern N P.base) :=
  bridge (spin N P.base hβ) P.r
    (rowAt P.k P.base P.t σ,x,rowAt P.k P.base (P.t+(2*P.r:ℕ)+2) σ)

def loss (hβ : 0 ≤ β) (σ τ : SpinConfiguration N) := gap P.k P.base hβ P.r P.t σ τ

theorem flat : ∀ x ∈ P.base, x P.k = 0 := face_flat _ _

theorem center_subset : P.center ⊆ P.interior :=
  level_subset_column _ _ _ (by omega)

theorem interior_subset : P.interior ⊆ P.slab := by
  unfold slab interior
  rw [column_succ _ _ _ (2*P.r+1),column_split_front]
  exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

theorem continuous_row : Continuous (P.row (N := N)) := continuous_rowAt _ _ _

theorem density_pos (hβ : 0 ≤ β) (σ : SpinConfiguration N) (x : Pattern N P.base) :
    0 < P.density hβ σ x := bridge_pos _ _ _

theorem continuous_density (hβ : 0 ≤ β) :
    Continuous (Function.uncurry (P.density (N := N) hβ)) :=
  (bridge (spin N P.base hβ) P.r).continuous.comp
    (((continuous_rowAt _ _ _).comp continuous_fst).prodMk
      (continuous_snd.prodMk ((continuous_rowAt _ _ _).comp continuous_fst)))

theorem loss_eq (hβ : 0 ≤ β) (σ τ : SpinConfiguration N) :
    P.loss hβ σ τ = Real.log (P.density hβ σ (P.row σ)) -
      Real.log (P.density hβ τ (P.row σ)) := rfl

theorem continuous_loss (hβ : 0 ≤ β) :
    Continuous (Function.uncurry (P.loss (N := N) hβ)) :=
  continuous_gap _ _ _ _ _ _

end Panel

abbrev Side := Fin 3 × Bool

def position (L : ℕ) (i : Side) : ℤ := if i.2 then (L:ℤ) else -(L:ℤ)

def panel (L b : ℕ) (r : Fin 3 → ℕ) (i : Side) : Panel :=
  ⟨i.1,L-b,r i.1,position L i - 1 - r i.1⟩

def retained (L b : ℕ) (r : Fin 3 → ℕ) : Finset Site :=
  Finset.univ.biUnion fun i => (panel L b r i).center

def boundary (L : ℕ) := box L \ box (L-1)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
