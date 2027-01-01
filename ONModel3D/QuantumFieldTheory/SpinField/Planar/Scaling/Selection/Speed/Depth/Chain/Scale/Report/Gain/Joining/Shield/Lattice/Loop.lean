module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Ancestor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Sleeve
import Mathlib.Tactic.Linarith

/-! In the inner annulus keep the true stopping layer and group all
higher cells by their observed mother. The outermost rows are
placed beyond the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)

variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L s.length ℓ N v R o)}

namespace Scene

open March (Zone Inside Legal Closed)
open Layer (Position Station)
open Layer.Spot (panel station)

variable {g : Scene L ℓ N v R o σ}
    {Z : Zone (g.mesh mask).balls} {hs : Sweep.State (Query L s.length ℓ N v R o)}
    {l : ℝ} {c : L.Index → Space}

open History (Disclosure)
open Layer.Sensor (board label)
open Layer.Spot (probes)
open Raw (Evidence Draw)
open Frontier.Letter.Physical (extract stopped common)
variable {x₀ y₁ : Draw L.region (L.State B U)}
    {hd : Jump m R (ranks s.length R) m₀ d}
    {hu : d ≤ L.level (source u.val)}

def renewed (g : Scene L ℓ N v R o σ) (mask : Issue L s.length → Prop) (d : ℕ)
    (u : Query L s.length ℓ N v R o) :=
  (g.mesh mask).middle (fun w => L.level (source w.val)+d ≤ L.level (source u.val)) u

def repeatPos (g : Scene L ℓ N v R o σ) (mask : Issue L s.length → Prop) (b₀ : U → B)
    (hd : Jump m R (ranks s.length R) m₀ d)
    (u : Query L s.length ℓ N v R o) (hu : d ≤ L.level (source u.val)) :=
  let Z := g.renewed mask d u
  (g.reenter mask hd u hu).position (station σ b₀ s (g.dossier d mask)) (fun _ => rfl)
    (assigned L ℓ N (L.level (source u.val)-d) (L.level (source u.val))
      (beyond Z.z Z.outer)) (fun _ he => assigned_low he)

theorem renew_low (hi : L.level i ≤ L.level (source u.val)-d) :
    (g.repeatPos mask b₀ hd u hu).cell i = point L ℓ N i := assigned_low hi

theorem renew_top (hi : L.level i = L.level (source u.val)) :
    (g.repeatPos mask b₀ hd u hu).cell i = point L ℓ N i := assigned_top g.separate hi

theorem renew_far (hi : L.level (source u.val) < L.level i) :
    ¬ Inside (g.renewed mask d u) hs ((g.repeatPos mask b₀ hd u hu).cell i) := by
  intro he
  let Z := g.renewed mask d u
  have hh : (g.repeatPos mask b₀ hd u hu).cell i = beyond Z.z Z.outer :=
    assigned_far (Nat.sub_le _ _) hi
  exact (beyond_dist _ _).not_ge (hh ▸ he.1.le)

theorem renew_edge (hi : L.level (source u.val)-d < L.level i)
    (hj : j ∈ children L i)
    (hc : ¬ (Inside (g.renewed mask d u) hs ((g.repeatPos mask b₀ hd u hu).cell i) ↔
      Inside (g.renewed mask d u) hs ((g.repeatPos mask b₀ hd u hu).cell j))) :
    L.level j = L.level (source u.val) ∨ L.level j = L.level (source u.val)-d := by
  have ht := child_layer hj
  by_cases hb : L.level (source u.val) < L.level i
  · left
    by_contra he
    have hw : L.level (source u.val) < L.level j := by omega
    exact hc (iff_of_false (renew_far hb) (renew_far hw))
  right
  by_contra he
  have hw : L.level (source u.val)-d < L.level j := by omega
  have heq : (g.repeatPos mask b₀ hd u hu).cell i = (g.repeatPos mask b₀ hd u hu).cell j :=
    assigned_child g.separate hj (not_lt.mp hb) hw
  exact hc (by rw [heq])

theorem renew_room :
    100*(g.mesh mask).side u ≤ (g.mesh mask).width u :=
  mul_le_mul_of_nonneg_right (show 100 ≤ (R:ℝ) by exact_mod_cast g.big) ((g.mesh mask).positive _).le

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
