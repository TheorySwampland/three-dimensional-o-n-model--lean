module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Zero extension changes the radius available for cancellation while preserving the original reading and its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label

open StatisticalMechanics Filter Finset
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open NonGaussian.Threshold (axial axial_pos axial_nonneg axial_antitone)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Layer.Match
local notation "Ω" => SpinConfiguration 2

variable {m p N n l : ℕ} {ν π : State} {α C z W : ℝ} {i o : Site} {w : Site → ℝ}

theorem enlarged (hN : 128 < N) (hn : width m/N ≤ n) (hn' : n < 2*(width m/N)) :
    ∃ p, m ≤ p ∧ width p ≤ 5*width m ∧ width p/N = 2*(n+1) := by
  have h : 0 < N := by omega
  have hm : width m < N*(n+1) :=
    (Nat.lt_mul_div_succ _ h).trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ hn))
  have hp : N*(n+1) ≤ 2*width m := by
    refine (Nat.mul_le_mul_left N (show n+1 ≤ 2*(width m/N) from hn')).trans ?_
    rw [mul_left_comm, mul_comm N]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  refine ⟨N*(n+1),?_,?_,?_⟩
  · unfold width at hm
    omega
  · unfold width at hp ⊢
    omega
  rw [width,mul_left_comm,Nat.mul_add_div h,Nat.div_eq_of_lt (by omega : 1 < N),add_zero]

def pad (m : ℕ) (w : Site → ℝ) (x : Site) : ℝ := if x ∈ box m then w x else 0

theorem pad_bound (hW : 0 < W) (hp : width p ≤ 5*width m)
    (hw : ∀ x ∈ box m, |w x| ≤ W/(width m:ℝ)^3) :
    ∀ x ∈ box p, |pad m w x| ≤ 125*W/(width p:ℝ)^3 := by
  intro x _
  unfold pad
  split
  next hx =>
    refine (hw x hx).trans ?_
    have hm' : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
    have hp' : 0 < (width p:ℝ) := Nat.cast_pos.mpr (width_pos _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (width p:ℝ) ≤ 5*width m := by exact_mod_cast hp
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3) hW.le).trans_eq
      (by ring)
  next =>
    rw [abs_zero]
    positivity

theorem coarse_pad (hmp : m ≤ p) (o : Site) (l : ℕ) (z : ℝ)
    (F : Fin 2 → Ω → ℝ) (w : Site → ℝ) (j : Fin 2) (σ : Ω) :
    coarse o l p z F (pad m w) j σ = coarse o l m z F w j σ := by
  unfold coarse blend
  symm
  refine (sum_congr rfl ?_).trans (sum_subset (Critical.Cut.box_subset hmp) ?_)
  · intro x hx
    rw [pad,ite_eq_left hx]
  intro x _ hx
  rw [pad,ite_eq_right hx,zero_mul]

theorem larger_region (hp : width p ≤ 5*width m) (h : Stair.Region π o (combine m l) i) :
    FreeExterior π (move (center o (combine m l) i) (box (3*width p*l))) := by
  refine FreeExterior.mono h (map_subset_map.mpr (Critical.Cut.box_subset ?_))
  rw [width_combine]
  have hh := Nat.mul_le_mul_right l hp
  have hl := Nat.mul_le_mul_right (width m) (show l ≤ width l by unfold width; omega)
  rw [mul_assoc,mul_comm (width p) l]
  rw [mul_comm (width p),mul_assoc,mul_comm (width m) l] at hh
  omega

theorem larger_multiplier (g : Growth ν α C) (hmp : m ≤ p) (hl : 1 ≤ l)
    (h : |Stair.multiplier ν m l z| ≤ 2) :
    z^2 ≤ Stair.allowance C 2 * (axial ν l / axial ν (width p*l)) := by
  have he : width m*l ≤ width p*l := Nat.mul_le_mul_right _ (by unfold width; omega)
  exact (Stair.multiplier_bound g hl h).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (axial_nonneg g.free _) (axial_pos g.free _)
      (axial_antitone g.free he)) (Stair.allowance_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label
end
