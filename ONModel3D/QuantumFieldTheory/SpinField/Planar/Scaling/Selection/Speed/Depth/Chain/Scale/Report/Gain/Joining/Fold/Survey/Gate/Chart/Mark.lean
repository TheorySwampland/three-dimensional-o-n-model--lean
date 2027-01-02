module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Supply
import Mathlib.Tactic.NormNum

/-! Use the mask that reveals just the unmodified reporting letters. The same mask and course apply independently of the test chosen at the center. -/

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

abbrev maskAt (L : Layout m) (n : ℕ) : Issue L n → Prop := marked (bare n)

abbrev sector (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (k d : ℕ) :=
  course (folder c g.positive g.raised (maskAt L n)) (N-k) (N+1-d)

abbrev ringZone (g : Scene L ℓ N v R o σ) (n m₀ : ℕ) :=
  outer (g.mesh (maskAt L n)).balls (seek (bare n)) o v (span R (ranks n R) m₀)

abbrev Plan (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (k d e t₀ : ℕ) :=
  Band (g.ringZone n m₀) (g.sector c k d) m₀ t₀
    (wideLength v (span R (ranks n R) m₀)) v (span R (ranks n R) m₀)
    (e+2*span R (ranks n R) m₀)

theorem plan_exists (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (k d : ℕ)
    (he : 9*e ≤ 8*v) (hv : 512*span R (ranks n R) m₀ ≤ v) :
    ∃ t₀, g.Plan c k d e t₀ :=
  wide_band (L := g.sector c k d) (u := (e:ℝ)) (g.mesh (maskAt L n)) c.ranks (seek (bare n)) o
    (fun _ _ => Iff.rfl) (fun i _ => g.small i.property.1) c.depth
    (by exact_mod_cast he) hv

theorem begins {x : Query L n ℓ N v R o}
    (hx : Visit (g.ringZone n m₀) (e+2*span R (ranks n R) m₀) x)
    (hs : 0 ≤ span R (ranks n R) m₀) :
    (e:ℝ) ≤ dist o ((g.mesh (maskAt L n)).center x) :=
  (le_add_of_nonneg_right (mul_nonneg zero_le_two hs)).trans hx.2.1.le

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
