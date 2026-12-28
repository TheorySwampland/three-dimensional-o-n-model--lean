module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The panel precision scale uses the square root of the
axial two-point function. The critical wired score is controlled
with the square root of the box density. Both units use the same
critical lattice state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial_antitone)
open NonGaussian.Bridge (freeGraph)
open Thermal.Dose.Transport (magnet magnet_pos)
open Thermal.Exclusion.Wall.Response.Vector (score outside outside_iff uniform_harmonic)
open Thermal.Length.Weak (left mem_left)
open Plan.Scale

variable {s d N : ℕ} {o : Site} {ν : State} {α C : ℝ}

theorem tau_score (hs : s ≤ d) (hN : d+1 ≤ N) (o : Site) :
    Relay.tau (move o (box s)) (move o (box d)) 1 ≤ score s (d+1) N := by
  have hd : Disjoint (left s N) (outside (d+1) N) := by
    refine disjoint_left.mpr fun x hx hx' => outside_iff.mp hx' ?_
    exact Critical.Cut.box_subset hs (mem_left.mp hx)
  have hb (x : ↥(box N)) (_ : x.val ∈ box (d+1)) (hx : x.val ∉ box d) :
      x ∈ outside (d+1) N := outside_iff.mpr hx
  refine (embed o 1 hs hN hb).trans_eq ?_
  rw [mode_swap _ hd,mode_one]
  rfl

theorem ratio (h : Growth ν α C) (hs : 1 ≤ s) :
    magnet ν (d+1) / magnet ν s ≤ C * leg ν d / leg ν s := by
  have hc := h.constant_pos
  have ha : leg ν s ≤ Real.sqrt C * magnet ν s := by
    rw [magnet,← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (h.density s hs).1
  have hb : magnet ν (d+1) ≤ Real.sqrt C * leg ν d := by
    rw [leg,← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt ((h.density (d+1) (Nat.succ_pos _)).2.trans
      (mul_le_mul_of_nonneg_left (axial_antitone h.free (Nat.le_succ d)) hc.le))
  rw [div_le_div_iff₀ (magnet_pos h.free hs) (leg_pos h.free _)]
  have he := leg_pos h.free d
  refine (mul_le_mul hb ha (leg_pos h.free s).le (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hc.le,mul_assoc]

theorem first_of_twist (h : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (o : Site) (s d : ℕ), 1 ≤ s → s ≤ d → Relay.FirstRate ν o s d K := by
  obtain ⟨l,hl,K,M,hK,hM,hp⟩ := Thermal.Length.Remote.peaks ht
  obtain ⟨B,hB,hb⟩ := uniform_harmonic h.free ht hK.le hM (by omega : 1 ≤ l)
    (hp ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩)
  refine ⟨max 1 (4*B*C),le_max_left _ _,?_⟩
  intro o s d hs hd
  have he := (tau_score hd (le_refl _) o).trans
    (hb s (d+1) (d+1) hs (hd.trans (Nat.le_succ _)))
  refine (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left (ratio h hs) hB.le)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (leg_pos h.free d).le) (leg_pos h.free s).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
