module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Frozen
import Mathlib.Tactic.Linarith

/-! A raw edge crossing the cut identifies its own true pixel, even
if the rest of the finite volume uses other sensors. -/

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

open Raw (Draw Evidence)
open Layer.Sensor (board label)
open Layer (angles)
open History (Disclosure)
variable {H : Layer.Board L.region (L.letter B U)}
    {P : Station H (panel σ b₀ s (g.dossier d mask))}
    {M : Position P Z}
    {F : Evidence (L.State B U)} {p' : Space}
    {x' y' : Draw L.region (L.State B U)}

namespace Arena

variable (A : Arena g mask Z a)

include A

theorem true_pixel {p : Pixel L} {j : Site} (hj : j ∈ σ p)
    (hc : ¬ (Inside Z hs (point L ℓ N (.inl p)) ↔ Inside Z hs (loc m ℓ N j))) :
    j ∈ L.pixels ℓ (.inl p) := by
  by_cases hi : Inside Z hs (point L ℓ N (.inl p))
  · have he : dist Z.z (point L ℓ N (.inl p)) ≤ Z.outer + A.halo :=
      hi.1.le.trans (le_add_of_nonneg_right
        ((by have := size_pos m ℓ N a; positivity : 0 ≤ 5*size m ℓ N a).trans (A.wide le_rfl)))
    rwa [← g.reads p (A.room he)]
  have hx : Inside Z hs (loc m ℓ N j) := by
    by_contra hn
    exact hc (iff_of_false hi hn)
  obtain ⟨q,hq,hj'⟩ := A.pixel_at (hx.1.le.trans (le_add_of_nonneg_right (tick_pos ..).le))
  obtain rfl := g.disjoint p q j hj hj'
  rwa [← g.reads p (g.covered hq)]

theorem raw (hp : ∀ u, P.source u = source u.val)
    (h : g.Holds (s := s) mask b₀ Z a l F)
    (hx : ∀ p, dist Z.z p ≤ l → Inside Z hs p)
    {j : ↥L.region} (hj : j.val ∈ pins σ i)
    (hc : ¬ (Inside Z hs (point L ℓ N i) ↔ Inside Z hs (loc m ℓ N j.val)))
    (hf : F.same x' y') (hn : M.Nearby i (loc m ℓ N j.val) x' y') : x'.1 j = y'.1 j := by
  rcases i with p|z
  · have hh := pixel_near (N := N) (A.true_pixel hj hc)
    exact (A.disclosure hp h hx (.inl p) (Nat.zero_le _)
      (hh.le.trans (half_le_self (size_pos ..).le)) hc hf hn).1 j hj
  exact (notMem_empty _ hj).elim

theorem cover_low (hp : ∀ u, P.source u = source u.val)
    (h : g.Holds (s := s) mask b₀ Z a l F) (hs' : Disclosure (b₀ ∘ Prod.snd) s)
    (hx : ∀ p, dist Z.z p ≤ l → Inside Z hs p)
    (hl : ∀ i, L.level i ≤ a → M.cell i = point L ℓ N i)
    (hi : L.level i ≤ a) (hj : j ∈ children L i)
    (hc : ¬ (Inside Z hs (M.cell i) ↔ Inside Z hs (M.cell j)))
    (hf : F.same x' y') (hn : M.Nearby i (M.cell j) x' y') :
    (board σ b₀).label j x' y' := by
  have hu : L.level j ≤ a := by
    rcases i with p|z
    · exact (notMem_empty _ hj).elim
    obtain ⟨d,_,rfl⟩ := mem_image.mp hj
    exact (Below.daughter z d).descends.bound.trans hi
  rw [hl i hi,hl j hu] at hc
  rw [hl j hu] at hn
  exact A.letter hp h hs' hx hi hj hc hf hn

theorem cover_raw (hp : ∀ u, P.source u = source u.val)
    (h : g.Holds (s := s) mask b₀ Z a l F)
    (hx : ∀ p, dist Z.z p ≤ l → Inside Z hs p)
    (hl : ∀ i, L.level i ≤ a → M.cell i = point L ℓ N i) (hm : M.spin = loc m ℓ N)
    {j : ↥L.region} (hj : j.val ∈ pins σ i)
    (hc : ¬ (Inside Z hs (M.cell i) ↔ Inside Z hs (M.spin j.val)))
    (hf : F.same x' y') (hn : M.Nearby i (M.spin j.val) x' y') : x'.1 j = y'.1 j := by
  have hu : L.level i ≤ a := by
    rcases i with p|z
    · exact Nat.zero_le _
    exact (notMem_empty _ hj).elim
  rw [hl i hu,hm] at hc
  rw [hm] at hn
  exact A.raw hp h hx hj hc hf hn

end Arena

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
