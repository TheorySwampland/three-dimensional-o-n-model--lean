module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Attach

/-! The retained tuple acts on the same test in reverse list order. The normality statement applies to a list of arbitrary length, including the empty one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber Carrier unit)
open Acceleration.Start.Local (clip)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y W : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
variable (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hV : V ⊆ X) {x : Fiber F u r X} (hd : Disjoint Y (named l))
    (hy : Y ⊆ X) (hw : Carrier F u r Y x.val)
open Slot (price price_pos)
open Acceleration.Start (damp)
open Acceleration.Start.Local (region)
open Acceleration.Support (point joined)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
variable (ha : a.val ≤ χ.val) {f : Table.Map (Fiber F u r X)}
    (hf : Symmetric a (fixed f)) {k : Site}
local notation "Obs" => Table.Map (Fiber F u r X)
set_option maxHeartbeats 550000
open Acceleration.Start.Transfer
open Scaling.Selection.Letter.Period.Magnetic
variable (U : ∀ i : ↥V, Space F v r {i.val})

def collect (a χ : Wide) (U : (∀ i : ↥V, Space F v r {i.val})) : List ↥V → (Obs →L[ℝ] Obs)
  | [] => ContinuousLinearMap.id ℝ _
  | i::t => (collect a χ U t).comp (loadLetter a χ (U i))

theorem collect_normal (a χ : Wide) (l : List ↥V) :
    Normal (collect (u := u) (X := X) a χ U l) := by
  induction l with
  | nil => exact fun y => (N.dirac y).property
  | cons i t ih => exact ih.comp (load_normal (u := u) (X := X) a χ (U i))

theorem collect_cons (a χ : Wide) (f : Obs) (i : ↥V) (l : List ↥V) :
    collect a χ U (i::l) f = collect a χ U l (loadLetter a χ (U i) f) := rfl

theorem collect_absent (a χ : Wide) (hi : i ∉ l) (m : Space F v r {i.val}) :
    collect (u := u) (X := X) a χ (Function.update U i m) l = collect a χ U l := by
  induction l with
  | nil => rfl
  | cons j t ih =>
    have hij : j ≠ i := fun h => hi (List.mem_cons.mpr (Or.inl h.symm))
    rw [collect,collect,Function.update_of_ne hij,ih (fun h => hi (List.mem_cons_of_mem _ h))]

theorem collect_tested (a χ : Wide) (i : ↥V) (hi : i ∈ l) (hn : l.Nodup)
    (μ : Space F u r X) (f : Obs) :
    Tested (fun m : Space F v r {i.val} => N.eval _ μ (collect a χ (Function.update U i m) l f)) := by
  induction l generalizing f with
  | nil => exact (List.not_mem_nil hi).elim
  | cons j t ih =>
    obtain ⟨hnj,hnt⟩ := List.nodup_cons.mp hn
    by_cases h : j = i
    · subst j
      simp only [collect_cons,Function.update_self,collect_absent U a χ hnj]
      exact load_tested a χ (k := i.val) ⟨_,(collect_normal U a χ t).act μ⟩ f
    simp only [collect_cons,Function.update_of_ne h]
    exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h)) hnt _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
