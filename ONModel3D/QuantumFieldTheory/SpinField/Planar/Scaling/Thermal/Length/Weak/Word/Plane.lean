module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Word.Copy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Reflect

/-! Choose a coordinate separating plane for one remote block. The inner window and its reflected copy remain separated at the original scale, including when the block lies on the negative side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Bridge.Arm
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Critical (mem_box_norm)
open Ring.Lattice.Certificate renaming phase → spinPhase
open Ring.Lattice.Certificate (continuous_phase)

namespace Word

theorem Copy.mono {I E : Type} [Fintype I] [Fintype E]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {G : NonGaussian.Bridge.Graph I E}
    {q : I → ℝ} {P : Site → I} {D D' : Finset Site} {s s' : ℕ} {C : ℝ}
    (h : Copy ν G q P D s C) (hD : D' ⊆ D) (hs : s' ≤ s) : Copy ν G q P D' s' C := by
  obtain ⟨F,hi,hf,hp,hw⟩ := h
  exact ⟨F,hi,fun x hx y hy => (hf x (hD hx) y (hD hy)).mono hs,hp,
    fun X Y hxy hx hy => hw X Y hxy (fun x hz => hD (hx x hz)) (fun y hz => hD (hy y hz))⟩

variable {w c : Site} {s l r : ℕ} {B : Finset Site} {k : ℤ} {β : ℝ}

def window (w : Site) (s : ℕ) := (box (3*s)).image (w+·)

def mirror (w : Site) (n : Normal) (k : ℤ) (x : Site) := n.mirror k (w+x) - w

theorem shift (w : Site) (n : Normal) (k : ℤ) (x : Site) :
    w + mirror w n k x = n.mirror k (w+x) := by unfold mirror; abel

theorem iso (w : Site) (n : Normal) (k : ℤ) : Isometry (mirror w n k) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [mirror,mirror,dist_sub_right,(n.mirror_isometry k).dist_eq,dist_add_left]

theorem pair (hβ : β ∈ Set.Ioc 0 betaChi) (w : Site) (n : Normal) (k : ℤ) (x y : Site) :
    twoPoint (XY.freeState β) (mirror w n k x - mirror w n k y) =
      twoPoint (XY.freeState β) (x-y) := by
  let ν := XY.freeState β
  have hm := n.mirror_preserving (free_regular hβ).reflection k
  let p := XY.evaluation (w+y) / XY.evaluation (w+x)
  let f := fun σ => XY.re (p (spinPhase σ))
  have hf : Continuous f :=
    XY.continuous_re.comp ((map_continuous p).comp continuous_phase)
  have he := integral_map hm.aemeasurable (f := f) (by
    rw [hm.map_eq]
    exact hf.aestronglyMeasurable)
  rw [hm.map_eq] at he
  rw [mirror,mirror,sub_sub_sub_cancel_right,show x-y = (w+x)-(w+y) by abel]
  change spinTwoPoint ν _ = spinTwoPoint ν _
  rw [← freeState_dipole hβ.1.le,← freeState_dipole hβ.1.le]
  exact he.symm

private theorem apart (n : Normal) (hk : 40*s ≤ (k - n.ht w).natAbs) :
    ∀ x ∈ box (3*s), ∀ y ∈ box (3*s), Far (18*s) x (mirror w n k y) := by
  intro x hx y hy
  have h : (↑(40*s:ℕ):ℝ) ≤ dist w (n.mirror k w) := by
    rw [n.dist_mirror,← Int.cast_sub,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    exact_mod_cast hk
  have h₀ := h.trans (dist_triangle w (w+x) (n.mirror k w))
  have h₁ := dist_triangle (w+x) (n.mirror k (w+y)) (n.mirror k w)
  rw [dist_comm w (w+x),dist_self_add_left] at h₀
  rw [(n.mirror_isometry k).dist_eq,dist_self_add_left,
    ← shift,dist_add_left] at h₁
  have hx' := mem_box_norm.mp hx
  have hy' := mem_box_norm.mp hy
  unfold Far
  push_cast at h₀ hx' hy' ⊢
  linarith only [h₀,h₁,hx',hy',Nat.cast_nonneg (α := ℝ) s]

theorem plane (hl : 20 ≤ l) (hB : ∀ y ∈ B, ‖y-c‖ ≤ 2*(r:ℝ))
    (hj : ∃ j : Fin 3, (30:ℤ)*r+(↑(l*s:ℕ):ℤ) ≤ |c j-w j|) :
    ∃ (n : Normal) (k : ℤ), Exterior.Side n k (window w s) B ∧
      (∀ y ∈ B, 10 * (r:ℝ) ≤ ‖n.mirror k y - c‖) ∧
      ∀ x ∈ box (3*s), ∀ y ∈ box (3*s), Far (18*s) x (mirror w n k y) := by
  obtain ⟨j,hj⟩ := hj
  let n := Normal.axis j
  have ha (x : Site) (hx : x ∈ window w s) :
      n.ht w - 4*(↑(3*s:ℕ):ℤ) ≤ n.ht x ∧ n.ht x ≤ n.ht w + 4*(↑(3*s:ℕ):ℤ) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    apply Exterior.range n
    rw [add_sub_cancel_left]
    exact (mem_box_norm.mp hz).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two)
  have hb (y : Site) (hy : y ∈ B) := Exterior.range n (hB y hy)
  have hc : n.ht c = 2*c j := by rw [show n = Normal.axis j from rfl,Normal.axis_ht]
  have hw : n.ht w = 2*w j := by rw [show n = Normal.axis j from rfl,Normal.axis_ht]
  have h := Nat.mul_le_mul_right s hl
  rcases le_total (w j) (c j) with hpos|hneg
  · rw [abs_of_nonneg (sub_nonneg.mpr hpos)] at hj
    refine ⟨n,n.ht c-21*r,Or.inl ⟨fun x hx => ?_,fun y hy => ?_⟩,
      fun y hy => Exterior.far n (hB y hy) ?_,apart n ?_⟩
    · have := ha x hx
      omega
    · have := hb y hy
      omega
    · omega
    · omega
  · rw [abs_of_nonpos (sub_nonpos.mpr hneg)] at hj
    refine ⟨n,n.ht c+21*r,Or.inr ⟨fun x hx => ?_,fun y hy => ?_⟩,
      fun y hy => Exterior.far n (hB y hy) ?_,apart n ?_⟩
    · have := ha x hx
      omega
    · have := hb y hy
      omega
    · omega
    · omega

end Word
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
