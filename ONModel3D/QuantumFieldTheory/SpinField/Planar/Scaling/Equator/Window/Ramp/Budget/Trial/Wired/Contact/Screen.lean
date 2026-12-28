module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Escape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Move
import Mathlib.Tactic.Ring
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! A one-site shell separates the inner cube even after identifying
the exterior of the large box with a single vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open Thermal.Length.Weak (mem_left)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Thermal.Ring.Patch (fixed oneRoot)
open XY.Current (internalBonds mem_internal)

variable {N d s a k : ℕ}

def screen (k N : ℕ) : Finset (Option ↥(box N)) :=
  Pair.inner k N \ Pair.inner (k-1) N

def ReturnBound (a : ℕ) (D : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop,
    ∀ s d : ℕ, 1 ≤ s → 4096 * (L*s) ≤ d → ∀ᶠ N : ℕ in atTop,
      ∀ x : ↥(box N), ‖x.val‖ = ↑(L*s:ℕ) →
      escape (Pair.graph d N) (Pair.inner (4*s) N) (screen (a*s) N) (some x) ≤
        ENNReal.ofReal (D * fixed (Pair.graph d N) (some x) (Pair.inner (a*s) N))

private theorem inside (hd : k ≤ d) (x : ↥(box N)) :
    oneRoot (outside (d+1) N) x ∈ Pair.inner k N ↔ x.val ∈ box k := by
  by_cases hx : x ∈ outside (d+1) N
  · have hn : x.val ∉ box k := fun h => outside_iff.mp hx (Critical.Cut.box_subset hd h)
    simp [oneRoot, hx, Pair.inner, hn]
  simp [oneRoot, hx, Pair.inner, mem_left]

theorem inside_screen (k N : ℕ) :
    Pair.inner k N \ screen k N = Pair.inner (k-1) N := by
  rw [screen, Finset.sdiff_sdiff_self_left]
  exact Finset.inter_eq_right.mpr (inner_mono (by omega))

theorem cut (hk : 1 ≤ k) (hd : k ≤ d) (e : ↥(internalBonds (box N))) :
    ((Pair.graph d N).left e ∈ Pair.inner k N ∧ (Pair.graph d N).right e ∈ Pair.inner k N) ∨
      ((Pair.graph d N).left e ∉ Pair.inner k N \ screen k N ∧
       (Pair.graph d N).right e ∉ Pair.inner k N \ screen k N) := by
  rw [inside_screen]
  simp only [Pair.graph, Thermal.Ring.identify, Function.comp_apply, inside hd, inside (by omega : k-1 ≤ d)]
  change (e.val.1 ∈ box k ∧ target e.val ∈ box k) ∨
    (e.val.1 ∉ box (k-1) ∧ target e.val ∉ box (k-1))
  by_cases he : e.val ∈ incidentBonds (box (k-1))
  · have hh := XY.Current.Packing.incident_box (k-1) he
    rw [Nat.sub_add_cancel hk] at hh
    exact .inl (mem_internal.mp hh)
  exact .inr (not_or.mp (mem_incident.not.mp he))

open Thermal.Length.Weak (fixed_embedding fixed_nonneg)

theorem cost_of_screen {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S H U W : Finset V) (x y : V)
    {D t : ℝ} (ht : 0 ≤ t) (hS : S ⊆ H) (hx : x ∉ U) (hw : W ⊆ U) (hU : H ⊆ U \ W)
    (hcut : ∀ e, (g.left e ∈ U ∧ g.right e ∈ U) ∨ (g.left e ∉ U \ W ∧ g.right e ∉ U \ W))
    (hD : 0 ≤ D) (hn : escape g H W y ≤ ENNReal.ofReal (D * fixed g y U)) :
    remainder g S H x y ht ≤ ENNReal.ofReal ((1+D) * Pair.moment g U x * fixed g y U) := by
  have hm : fixed g y S ≤ fixed g y U :=
    fixed_embedding g g (.refl _) (.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
      (S := S) (T := U) (fun _ hi => hS.trans (hU.trans Finset.sdiff_subset) hi) y
  have hc := split g S H U W x y ht hS hx hw hU hcut
  refine hc.trans ((mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal hm) hn) _).trans_eq ?_)
  have hp : 0 ≤ fixed g y U := fixed_nonneg ..
  have hb : 0 ≤ Pair.moment g U x := Thermal.Length.Arrival.four_nonneg ..
  rw [← ENNReal.ofReal_add hp (mul_nonneg hD hp), ← ENNReal.ofReal_mul hb]
  exact congrArg ENNReal.ofReal (by ring)

/-- The direct term is absorbed by enlarging the pinned set. -/
theorem ReturnBound.cost {D : ℝ} (h : ReturnBound a D) (ha : 5 ≤ a) (hD : 0 ≤ D) :
    Cost a (1+D) := by
  filter_upwards [h,eventually_ge_atTop a] with L hL hl
  intro s d hs hd
  filter_upwards [hL s d hs hd] with N hn
  intro x hx t ht
  have hv := Nat.mul_le_mul_right s ha
  have hw := Nat.mul_le_mul_right s hl
  have hu : a*s ≤ d := by omega
  let g := Pair.graph d N
  let S := Pair.inner s N
  let H := Pair.inner (4*s) N
  let U := Pair.inner (a*s) N
  let W := screen (a*s) N
  let y := some x
  have hS : S ⊆ H := inner_mono (by omega)
  have hU : H ⊆ U \ W := by
    unfold U W
    rw [inside_screen]
    exact inner_mono (by omega)
  exact cost_of_screen g S H U W none y ht hS (by simp [U,Pair.inner])
    Finset.sdiff_subset hU (cut (by omega) hu) hD (hn x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
end
