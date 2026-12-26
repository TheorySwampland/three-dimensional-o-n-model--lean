module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Local.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Local.Read
public import Mathlib.Order.Filter.Curry

/-! Read one common table of point-split coefficients. First make the
lattice fine at fixed splitting width, then let that width decrease.
The cutoff at the square of the width is used only to estimate ties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

abbrev Stage := ℝ × ℕ

def fine : Filter Stage := (𝓝[>] (0:ℝ)).curry atTop

instance : fine.NeBot := by
  refine neBot_iff.mpr fun he => ?_
  have hf : ∀ᶠ _ : Stage in fine, False := by rw [he]; simp
  change ∀ᶠ _ : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ _ : ℕ in atTop, False at hf
  simp at hf
  exact hf.elim fun a ha => (lt_irrefl a) (ha a)

def cluster : Ultrafilter Stage := Ultrafilter.of fine

theorem cluster_le : (cluster : Filter Stage) ≤ fine := Ultrafilter.of_le _

theorem mesh_limit : Tendsto (Prod.snd : Stage → ℕ) fine atTop :=
  tendsto_snd.mono_left curry_le_prod

theorem width_limit : Tendsto (Prod.fst : Stage → ℝ) fine (𝓝[>] 0) :=
  tendsto_fst.mono_left curry_le_prod

theorem width_pos : ∀ᶠ a in fine, 0 < a.1 :=
  width_limit.eventually self_mem_nhdsWithin

def spot (x : Point 2) (a : Stage) := cube a.2 x a.1

def reflect (w : Ring.Wall) (v : Stage → Dose) (a : Stage) :=
  Replica.Free.mirrorDose w.axis (w.height a.2) (v a)

def Located (L : Filter Stage) (v : Stage → Dose) (x : Point 2) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in L, ∀ i ∈ (v a).support, dist (point a.2 i) x < ε

structure Smooth (L : Filter Stage) (v : Stage → Dose) (x : Point 2) : Prop where
  prob : ∀ᶠ a in L, Prob (v a)
  located : Located L v x
  small : ∀ᶠ a in L, ∀ y : Site,
    sum (v a) (fun i => if a.1^2 ≤ dist (point a.2 i) (point a.2 y) then 0 else 1) ≤
      125 * a.1^3

structure Packet (L : Filter Stage) (P : Stage → List Dose) (X : List (Point 2)) : Prop where
  length : ∀ᶠ a in L, (P a).length = X.length
  prob : ∀ᶠ a in L, Probability (P a)
  located : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in L, ∀ p, Picks (P a) p →
    List.Forall₂ (fun i x => dist (point a.2 i) x < ε) p X
  small : ∀ᶠ a in L, (P a).Pairwise (fun w v => near a.2 (a.1^2) w v ≤ 125*a.1^3)

def value (ν : State) (z : UnitFn) (P N : Stage → List Dose) (a : Stage) :=
  (table ν z a.2 (P a) (N a)).re

def coeff (ν : State) (z : UnitFn) (P N : Stage → List Dose) :=
  limUnder (cluster : Filter Stage) (value ν z P N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
