module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Local

/-! The same finite-volume pair is used for the unmarked reverse
term, the ordinary forward exchange, and the loss at an inner hit.
Both remote labels may occupy a single site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving

open Current.Twist.Row.Aperture.Saving (Cell)
open Current.Twist.Row.Aperture.Saving renaming pair → pairLabel, read → tableRead
open Current.Twist.Row.Aperture.Saving.Forward
open Thermal.Length
open NonGaussian Bridge Bridge.Arm
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open StatisticalMechanics.PhaseDiagram Scaling.Record
open scoped ENNReal

variable {τ : Length.Band}
local notation "G" N => Clock.graph τ N

variable {N j d : ℕ} {C : ℝ}

theorem read_plain (x y u v : Cell N) :
    tableRead (G N) 1 (pairLabel (x,y)) (pairLabel (u,v)) =
      ENNReal.ofReal (kernel (G N) 1 (plain (x,y) u v)) := by
  rw [tableRead,Sector.residual_one,tips_charge,tips_charge,kernel,Graph.weaken_one]
  rfl

theorem plain_four (x y u v : Cell N) :
    kernel (G N) 1 (plain (x,y) u v) =
      fourPoint (XY.freeLaw τ (box N)) x.val y.val u.val v.val := by
  rw [kernel,Graph.weaken_one]
  exact freeGraph_fourPoint _ _ x y u v

theorem plain_le (x y u v : Cell N) :
    kernel (G N) 1 (plain (x,y) u v) ≤ fourPoint (XY.freeState τ) x.val y.val u.val v.val := by
  rw [kernel,Graph.weaken_one]
  refine (Return.free_charge (in_band τ.property).1.le _).trans_eq ?_
  simp only [plain,tips,map_div,map_mul,relabel_evaluation]
  rfl

def PairBound (τ : Length.Band) (j d : ℕ) (C : ℝ) : Prop :=
  ∀ x u v : Site, (2:ℝ)^(j-d) ≤ dist u x → (2:ℝ)^(j-d) ≤ dist v x →
    fourPoint (XY.freeState τ) x x u v ≤ C * amplitude (XY.freeState τ) (2^j) * axial (XY.freeState τ) (2^j)

theorem PairBound.plain (h : PairBound τ j d C) {x u v : Cell N}
    (hu : (2:ℝ)^(j-d) ≤ dist u.val x.val) (hv : (2:ℝ)^(j-d) ≤ dist v.val x.val) :
    kernel (G N) 1 (Current.Twist.Row.Aperture.Saving.Forward.plain (x,x) u v) ≤ C * amplitude (XY.freeState τ) (2^j) * axial (XY.freeState τ) (2^j) :=
  (plain_le (τ := τ) x x u v).trans (h _ _ _ hu hv)

theorem PairBound.read (h : PairBound τ j d C) {x : Cell N} {u : Cell N × Cell N}
    (hu : (2:ℝ)^(j-d) ≤ dist u.1.val x.val) (hv : (2:ℝ)^(j-d) ≤ dist u.2.val x.val) :
    tableRead (G N) 1 (pairLabel (x,x)) (pairLabel u) ≤
      ENNReal.ofReal (C * amplitude (XY.freeState τ) (2^j) * axial (XY.freeState τ) (2^j)) := by
  rw [read_plain]
  exact ENNReal.ofReal_le_ofReal (h.plain hu hv)

theorem PairBound.insertion (h : PairBound τ j d C) (x a b : Cell N)
    (ha : (2:ℝ)^(j-d) ≤ dist a.val x.val) (hb : (2:ℝ)^(j-d) ≤ dist b.val x.val) :
    Mark.insertion τ N (a.val,b.val) x.val ≤ C * amplitude (XY.freeState τ) (2^j) * axial (XY.freeState τ) (2^j) := by
  rw [Mark.insertion,ite_eq_left (show a.val ∈ box N ∧ b.val ∈ box N ∧ x.val ∈ box N from
    ⟨a.property,b.property,x.property⟩),fourPoint_swap,← plain_four (τ := τ) x x a b]
  exact (half_le_self (nonneg ..)).trans (h.plain ha hb)


theorem pair_bound (hb : Bounds) (d : ℕ) :
    ∃ C > (0:ℝ), ∀ (τ : Length.Band), ∀ j ≥ d, (2:ℝ)^j * m τ ≤ 1 → PairBound τ j d C := by
  obtain ⟨U,hU,hu⟩ := hb.triple d
  refine ⟨U,hU,fun τ j hj hm x u v h₁ h₂ => ?_⟩
  rw [fourPoint_swap]
  exact hu τ j hm hj x u v (by simpa only [dist_eq_norm] using h₁)
    (by simpa only [dist_eq_norm] using h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
end
