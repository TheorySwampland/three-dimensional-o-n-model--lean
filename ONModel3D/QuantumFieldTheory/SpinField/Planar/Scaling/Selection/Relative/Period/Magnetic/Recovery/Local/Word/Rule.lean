module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.All
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial


/-! Use one fixed response law on ordinary magnetic words. Keep the tests at their given jet orders and the same hard cutoff in every subregion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {A B : ℝ} {w t : Family}

open MeasureTheory Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Magnetic.Insertion (hard halveBy)
open Selection.Return.Local.Response
open Placement (place)
open Critical (Spacing)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}

structure Data (n : ℕ) where
  density : Family → Point 2 → Jet ℂ n
  pairTest : ℝ → Jet ℂ n

namespace Data

variable (D : Data n)

def clipped (w : Family) (t : ℝ) :=
  hard (fun i => (w.2 i).center) (fun i => (w.2 i).first) t (D.density w)

def subtraction (P : Family → Jet ℂ n) (w : Family) (k : ℕ) (t : ℝ) :=
  halveBy (P w) (k • D.pairTest t)

def cost (P : Family → Jet ℂ n) (w : Family) (k : ℕ)
    (S : Set (Point 2)) (t : ℝ) :=
  (∫ y in S, D.clipped w t y) - D.subtraction P w k t

end Data

structure Rule (F : Network.Flow.Frame κ) (P : Family → Jet ℂ n)
    (H : Family → Jet ℂ (n+1)) (D : Data n) : Prop where
  fit : Fit F
  low : Initial.Place.Invariant F P
  high : Initial.Place.Invariant F H
  project : ∀ w, Valid F w → Plain w → Jet.project n (H w) = P w
  swap : ∀ w t, Reorders w t → ∀ y, D.density w y = D.density t y
  affine : ∀ w, Mark.Interior w → ∀ y, (∀ i, (w.2 i).center ≠ y) → ∀ c (d : Spacing),
    d.val^3 • D.density (place c d w) (c + d.val • y) = D.density w y
  integrable : ∀ w, Mark.Interior w →
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (D.clipped w t)
  contact : ∀ w, Valid F w → Plain w → ∀ (i : Fin w.1) (R : ℝ), 0 < R →
    (∀ j, j ≠ i → R < ‖(w.2 i).center - (w.2 j).center‖) →
    ∃ b, Tendsto (fun t =>
      (∫ z in Contact.annulus R (t*(w.2 i).first), D.density w ((w.2 i).center+z)) -
        D.subtraction P w 1 t) (𝓝[>] 0) (𝓝 b)
  whole : ∀ w, Valid F w → Plain w →
    Tendsto (fun t => (∫ z, D.clipped w t z) - D.subtraction P w w.1 t)
      (𝓝[>] 0) (𝓝 (Jet.dot n (H w)))

namespace Rule

variable {D : Data n} (r : Rule F P H D)
include r

theorem away {S : Set (Point 2)} (hw : Mark.Interior w)
    (hz : ∀ i, ∃ c > 0, ∀ z ∈ S, c ≤ radius (z - (w.2 i).center)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (D.clipped w t) ∧ Set.EqOn (D.clipped w t) (D.density w) S := by
  have he (j : Fin w.1) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, t*(w.2 j).first < radius (z - (w.2 j).center) := by
    obtain ⟨c,hc,ha⟩ := hz j
    filter_upwards [(Insertion.Shrinks.radius (w.2 j).first_pos).tendsto.eventually
      (gt_mem_nhds hc)] with t ht z h
    exact lt_of_lt_of_le ht (ha z h)
  filter_upwards [r.integrable w hw,eventually_all.mpr he] with t ht hh
  refine ⟨ht,fun z hz => ?_⟩
  rw [Data.clipped,hard,ite_eq_left (fun j => hh j z hz)]

theorem remote {S : Set (Point 2)} (hs : MeasurableSet S) (hw : Mark.Interior w)
    (hz : ∀ i, ∃ c > 0, ∀ z ∈ S, c ≤ radius (z - (w.2 i).center)) :
    IntegrableOn (D.density w) S := by
  obtain ⟨t,ht,he⟩ := (r.away hw hz).exists
  exact ht.integrableOn.congr_fun he hs

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
