module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Pin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Series

/-! Short a separating shell at each endpoint at the temperature
of the row. The point-to-shell factors retain that temperature.
Only the intervening wire will be compared with the critical wire. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale

open Critical Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_one)
open Stress.Fixed.Construction.WallGate (region mem_region region_mono region_union
  region_disjoint)
open Stress.Fixed.Construction.WallGate.Thin (mem_move_iff)
open Stress.Fixed.Construction.WallGate.Thin.Power (shell shell_norm mem_shell series
  moment_identify)
open Ring.Patch (fixed τ oneRoot root)
open Length.Weak (level level_pos)

variable {β H σ C K : ℝ} {r N : ℕ}

open Stress.Fixed.Construction.WallGate.Thin.Power (local_edge inner_subset swap_le)

section
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (g : NonGaussian.Bridge.Graph V E)

theorem pin (x : V) (S : Finset V) (hx : x ∉ S) : τ g {x} S ≤ fixed g x S := by
  let f : Option (Option V) → Option V := fun y => y.elim (some x) id
  have he : f ∘ root {x} S = oneRoot S := by
    funext y
    by_cases h : y = x
    · subst y
      simp [root,oneRoot,f,hx]
    by_cases ht : y ∈ S <;> simp [root,oneRoot,f,h,ht]
  have hf : Ring.identify (Ring.identify g (root {x} S)) f = Ring.identify g (oneRoot S) :=
    congrArg (Ring.identify g) he
  have hu := moment_identify (Ring.identify g (root {x} S)) f none (some none)
  rw [hf] at hu
  rw [← Length.Weak.response_eq_fixed, response_one,show oneRoot S x = some x from ite_eq_right hx]
  exact hu

theorem pair (x y : V) (h : x ≠ y) : response g 1 x y ≤ τ g {x} {y} := by
  have hu := moment_identify g (root {x} {y}) x y
  have hx : root {x} {y} x = none := ite_eq_left (Finset.mem_singleton_self _)
  have hy : root {x} {y} y = some none := by simp [root,h.symm]
  rw [hx,hy] at hu
  rw [response_one]
  exact hu
end

def wire (hb : 0 ≤ β) (N : ℕ) (S T : Finset Site) : ℝ :=
  τ (freeGraph hb (box N)) (region (box N) S) (region (box N) T)

theorem split (hb : 0 ≤ β) (N : ℕ) {x : Site} {T : Finset Site} (hr : 1 ≤ r)
    (ht : ∀ y ∈ T, (r:ℝ) < ‖y-x‖) :
    wire hb N {x} T ≤ wire hb N {x} (T ∪ shell x r) *
      wire hb N ({x} ∪ shell x r) T := by
  let Ω := box N
  let L := region Ω (move x (box (r-1)))
  let U := region Ω (move x (box r))
  let F := region Ω (shell x r)
  have hLU : L ⊆ U := region_mono (inner_subset x r)
  have hu : L ∪ F = U := by
    ext i
    simp only [L,U,F,Finset.mem_union,mem_region,mem_shell]
    exact ⟨fun h => h.elim (fun hl => inner_subset x r hl) And.left,fun hx =>
      or_iff_not_imp_left.mpr fun hl => ⟨hx,hl⟩⟩
  have hv : Uᶜ ∪ F = Lᶜ := by
    ext i
    simp only [L,U,F,Finset.mem_union,Finset.mem_compl,mem_region,mem_shell]
    exact ⟨fun h => h.elim (fun hu => fun hl => hu (inner_subset x r hl)) And.right,
      fun hl => or_iff_not_imp_left.mpr fun h => ⟨not_not.mp h,hl⟩⟩
  have hs : ({x} : Finset Site) ⊆ move x (box (r-1)) :=
    Finset.singleton_subset_iff.mpr (mem_move_iff.mpr (mem_box_norm.mpr (by simp)))
  unfold wire
  rw [region_union,region_union]
  refine series _ (L := L) (R := Uᶜ) (F := F) ?_ ?_ ?_ ?_
  · exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_compl.mp hj) (hLU hi)
  · rw [hv]
    exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_compl.mp hi) (region_mono hs hj)
  · rw [hu]
    exact region_disjoint (Finset.disjoint_left.mpr fun i hi hj =>
      (ht i hj).not_ge (mem_box_norm.mp (mem_move_iff.mp hi)))
  · intro e
    rw [hu,hv]
    simp only [Finset.mem_compl]
    exact local_edge Ω x hr e

theorem region_single (x : ↥(box N)) : region (box N) {x.val} = {x} := by
  ext y
  simp only [mem_region,Finset.mem_singleton,Subtype.ext_iff]

def Arm (H : ℝ) : Prop :=
  ∀ β, ∀ hb : β ∈ Set.Ioc 0 betaChi, ∀ r : ℕ, 1 ≤ r →
    ∀ N : ℕ, ∀ x : ↥(box N), ∀ S : Finset ↥(box N),
    (∀ i ∈ S, (r:ℝ) ≤ 4 * ‖i.val-x.val‖) →
      fixed (freeGraph hb.1.le (box N)) x S ≤ H * level β r

theorem Arm.split (h : Arm H) (hb : β ∈ Set.Ioc 0 betaChi)
    (x : ↥(box N)) {T : Finset Site} (hr : 1 ≤ r)
    (ht : ∀ y ∈ T, (r:ℝ) < ‖y-x.val‖) :
    wire hb.1.le N {x.val} T ≤ H * level β r *
      wire hb.1.le N ({x.val} ∪ shell x.val r) T := by
  have he (y : Site) (hy : y ∈ T ∪ shell x.val r) : (r:ℝ) ≤ ‖y-x.val‖ :=
    (Finset.mem_union.mp hy).elim (fun h => (ht y h).le) (fun h => (shell_norm h).ge)
  have hx : x ∉ region (box N) (T ∪ shell x.val r) := by
    intro h'
    have hn := he _ (mem_region.mp h')
    rw [sub_self,norm_zero] at hn
    exact hn.not_gt (Nat.cast_pos.mpr hr)
  refine (Scale.split hb.1.le N hr ht).trans
    (mul_le_mul_of_nonneg_right ?_ (Ring.Patch.nonneg ..))
  unfold wire
  rw [region_single]
  refine (pin _ _ _ hx).trans (h β hb r hr N x _ ?_)
  intro y hy
  exact (he _ (mem_region.mp hy)).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))

theorem wire_comm (hb : 0 ≤ β) (N : ℕ) {S T : Finset Site} (hd : Disjoint S T) :
    wire hb N S T = wire hb N T S :=
  le_antisymm (swap_le _ (region_disjoint hd)) (swap_le _ (region_disjoint hd.symm))

theorem wire_le (hb : β ∈ Set.Ioc 0 betaChi) (N : ℕ) (S T : Finset Site) :
    wire hb.1.le N S T ≤ Stress.Fixed.Construction.WallGate.Thin.wire (box N) S T := by
  unfold wire Stress.Fixed.Construction.WallGate.Thin.wire τ
  rw [XY.fourier_eq, XY.fourier_eq]
  exact XY.comparison _ (freeGraph hb.1.le (box N)).nonneg (fun _ => hb.2) 1 _ 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale
end
