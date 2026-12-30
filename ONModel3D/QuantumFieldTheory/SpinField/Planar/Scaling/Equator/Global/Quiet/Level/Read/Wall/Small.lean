module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For small radii it suffices to estimate by finite energy the
spins on a single wall that are close to the old record. This works
even when the desired number of separate walls exceeds the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Finset MeasureTheory StatisticalMechanics Prior.Volume Prior.Sheet
open NonGaussian (betaChi)
open Window.Ramp.Budget (FiniteCover)
open Plane (sample)

variable {m n R : ℕ} {J P T : Finset Site} {c : Site} {C Q K A : ℝ}

theorem neighbor_size (Y : Finset Site) : (neighborhood Y).card ≤ 13 * Y.card := by
  have hb : (incidentBonds Y).card ≤ 6 * Y.card := by
    unfold incidentBonds
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    rw [card_product,card_univ,Fintype.card_fin]
    omega
  rw [neighborhood]
  exact (card_union_le _ _).trans ((Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hb) (card_image_le.trans hb))) _).trans (by omega))

def short (Q C : ℝ) := C*8^3 + 12 * |betaChi| * 13*smallCost Q

theorem Band.short_expense (h : Band m c R J P T) (hs : Sparse J Q)
    (hn : 0 < n) (hr : R ≤ 2048*n^2) (hc : FiniteCover C 3) :
    Expense (sample m).toMeasure (fun x => gain m J P T x - short Q C*(n:ℝ)^3) 7 := by
  obtain ⟨s,hu,he⟩ := h.single hs hn hr
  let W := away c s R n J
  let Y := near c s R n J
  have hw : W ⊆ move c (box (2*R)) := away_inside.trans (h.shell_inside hu)
  have hy : Y ⊆ move c (box (2*R)) := near_inside.trans (h.shell_inside hu)
  have hd : Disjoint (J ∪ W ∪ P) Y :=
    disjoint_union_left.mpr ⟨near_disjoint,(h.shell_apart hu).mono_right near_inside⟩
  have hi : neighborhood (J ∪ W ∪ P ∪ Y) ⊆ box m :=
    h.region (union_subset (union_subset (union_subset h.pins hw) h.first) hy)
  obtain ⟨e⟩ := Window.Ramp.Budget.Density.energy
    (Window.Ramp.Budget.Density.in_region PhaseDiagram.XY.aligned hi) hd
    (subset_union_right : neighborhood Y ⊆ Y ∪ neighborhood Y)
  have h₁ := separated (m := m) e near_disjoint hi
  have h₂ := (h.reduction hu hn hc).add h₁
  rw [show (4:ℝ)+3 = 7 by norm_num] at h₂
  refine h₂.mono (continuous_gain.sub continuous_const) fun x => ?_
  have ht : ((neighborhood Y).card : ℝ) ≤ 13*(Y.card:ℝ) := by exact_mod_cast neighbor_size Y
  have hb := mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 13)))
    (by positivity : 0 ≤ 12*|betaChi|)
  dsimp only [short,Y,W] at hb ⊢
  linarith only [hb]

theorem Band.short_rare (h : Band m c R J P T) (hs : Sparse J Q)
    (hn : 0 < n) (hr : R ≤ 2048*n^2) (hc : FiniteCover C 3)
    (ha : 8 ≤ A) (hk : 0 < K) (hl : short Q C ≤ K) :
    Rare (sample m).toMeasure (fun x => gain m J P T x / threshold A K) n := by
  let D := fun x => gain m J P T x - short Q C*(n:ℝ)^3
  have hD : Expense (sample m).toMeasure D A :=
    (h.short_expense hs hn hr hc).raise (by linarith only [ha])
  have hi : Layers (sample m).toMeasure (gain m J P T) A K n
      (fun _ : Fin (n^2) => fun _ => 0) (fun _ => D) := by
    refine ⟨Fintype.card_fin _,fun _ => hD,fun _ => continuous_const,fun _ _ => le_rfl,?_,?_⟩
    · simp only [prod_const,card_univ,Fintype.card_fin,zero_pow (pow_pos hn 2).ne',integral_zero]
      positivity
    intro i x
    dsimp only [D]
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (n:ℝ)^3)]
  exact hi.rare (by linarith only [ha]) hk hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
