module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common regular parameter fixes the inner hole, a distant
auxiliary hole, and all finite truncations of the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout

open Set Metric
open Equator.Loop.Time.Lower.Frame (Halo)
open Equator.Loop.Time.Lower.Contact (openSquare openSquare_open squareUnion squareUnion_open squareUnion_window)
open Planar.Recovery.Plane.Contact (closure_squareUnion_subset squareUnion_mono)
open scoped Classical

variable {a t : ℝ} (ha : 0 < a)

variable {μ : FieldLaw 2} {F : Finset ℂ}

theorem valid_pair (ht : t ∈ Ioo (0:ℝ) 1) (hf : safe a F) (hn : F.Nonempty)
    (hs : Halo.Smooth ![innerHalo ha,border ha F] μ t) :
    Halo.Valid ![innerHalo ha,border ha F] μ t := by
  refine ⟨ht,hs,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨0,inner_contains ha ht (mem_closedBall_self ha.le)⟩
    exact border_present ha ht hn
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact outer_apart ha ht hf
  · exact (outer_apart ha ht hf).symm
  · exact (h rfl).elim

def distant (a : ℝ) : Finset ℂ := {((4*a:ℝ):ℂ)}

include ha in
theorem distant_away {c : ℝ} (hc : c ≤ 4*a) : ∀ z ∈ distant a, z ∉ openSquare 0 c := by
  intro z hz hx
  have h := (axis.mp hx).1
  rw [Finset.mem_singleton.mp hz,Complex.ofReal_re,abs_of_pos (by positivity)] at h
  exact h.not_ge hc

theorem simultaneous (μ : FieldLaw 2) (hf : Cover a F) :
    ∃ t ∈ Ioo (0:ℝ) 1,
      Halo.Smooth ![innerHalo ha,border ha F,outerHalo ha] μ t ∧
      Halo.Valid ![innerHalo ha,border ha (distant a)] μ t ∧
      ∀ m : ℕ, ∃ J : Finset ℂ, Extension a m J ∧
        Halo.Valid ![innerHalo ha,border ha (F ∪ J)] μ t := by
  choose f hf' using exists_extension ha
  let family : Option ℕ → Finset ℂ
    | none => distant a
    | some m => F ∪ f m
  obtain ⟨t,ht,hs⟩ := Halo.simultaneous (K := Option (Option ℕ))
    (I := fun o => Fin (o.elim 3 fun _ => 2)) μ
    (fun o => match o with
      | none => ![innerHalo ha,border ha F,outerHalo ha]
      | some j => ![innerHalo ha,border ha (family j)])
  refine ⟨t,ht,hs none,valid_pair ha ht (distant_away ha (by linarith))
    (Finset.singleton_nonempty _) (hs (some none)),fun m => ?_⟩
  exact ⟨f m,hf' m,valid_pair ha ht (union_safe ha hf (hf' m))
    (hf.inhabited.mono Finset.subset_union_left) (hs (some (some m)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Layout
end
