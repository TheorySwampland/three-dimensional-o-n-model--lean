module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Census
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single chosen witness chain has the required spatial trail. This gives the marginal alarm estimate without a shared volume cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Shield.Layer (Issue Sensor Spot)
open Shield.Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

open March (Band Visit)
open Raw.Gate (bare list registered)
open Frontier (Batch)
open Real (exp)

variable {σ : Sensor L} {g : Scene L ℓ N v R o σ}
    {α δ β : ℝ} {m₀ k d e t₀ : ℕ}
    {c : Choice R (ranks n R) m₀ α δ β}

namespace Scene

set_option maxHeartbeats 1200000 in
theorem choice_batch (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (p : g.Plan c k d e t₀)
    (hv : 512*span R (ranks n R) m₀ ≤ v)
    {I : Finset (Query L n ℓ N v R o)} (hI : I ∈ g.choices c p) :
    Batch (Zoom.ledger g c (maskAt L n) k d) 0 I := by
  let M := g.mesh (maskAt L n)
  obtain ⟨hb,hh,_,u,hu,hi⟩ := registered (c.budget M) p (Nat.cast_nonneg _) hI
  have hr := zero_lt_one.trans_le c.big
  have hn := Nat.cast_nonneg (α := ℝ) v
  have hw (i : Query L n ℓ N v R o) : M.width i ≤ R :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) (g.small i.property.1)
  have hz (i : Query L n ℓ N v R o) : dist o (M.center i) ≤ (v:ℝ)+10*R :=
    i.property.2.trans (scope_le v R (size_pos ..))
  refine Zoom.batch (LocalList.batch ⟨?_,fun _ => ?_⟩ hb)
    (fun _ => Zoom.trailhead hr (fun i => (hw i).trans c.wide) hu hh hi)
  · intro i _ j _
    rw [ite_eq_left rfl]
    change dist (M.center i) (M.center j) + M.width i + M.width j ≤ _
    have he := hz i
    rw [dist_comm] at he
    linarith only [he,hz j,hw i,hw j,hv,c.wide,Nat.cast_nonneg (α := ℝ) R,
      dist_triangle (M.center i) o (M.center j)]
  have hc := Nat.cast_le (α := ℝ) |>.mpr hh
  rw [Nat.cast_add,Nat.cast_one] at hc
  have hd := (wide_rate hn hr).1.trans hc
  rw [one_div,inv_mul_eq_div,div_le_iff₀' (by positivity)] at hd
  exact hd

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
