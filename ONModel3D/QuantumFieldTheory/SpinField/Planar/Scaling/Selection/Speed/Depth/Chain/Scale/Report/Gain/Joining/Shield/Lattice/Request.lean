module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Survey
import Mathlib.Tactic.Linarith

/-! A local prefix is obtainable from earlier queries once the standing
initial records and the top mother labels have been supplied. -/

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

open Raw (Evidence)
open Raw.Exchange (Access)
open Frontier.Letter.Physical (extract daughter_level)
open Layer.Spot (Schedule available)

theorem next_up (hb : Below L i j) (he : L.level i = L.level j + 1) :
    ∃ z : ↥L.nodes, i = .inr z ∧ j ∈ children L (.inr z) := by
  have hu := hb.descends
  clear hb
  cases hu with
  | first => omega
  | @step z d hh =>
    exact ⟨z,hh.same (he.trans (daughter_level z d)),mem_image.mpr ⟨d,mem_univ _,rfl⟩⟩

theorem mother (A : Arena g mask Z a)
    (hj : j ∈ group L (source u.val) R) (hl : L.level j < a) :
    ∃ z : ↥L.nodes, j ∈ children L (.inr z) ∧ L.level (.inr z) ≤ a ∧
      ∀ v, g.Before mask u (.inr (z,v)) := by
  have hu := group_dist (ℓ := ℓ) (N := N) hj
  obtain ⟨i,hi,hb⟩ := g.above ((Nat.succ_le_of_lt hl).trans A.top) (Nat.le_succ _)
    (g.within u.property (hu.trans (mul_le_mul_of_nonneg_right
      (by linarith) (size_pos ..).le)))
  obtain ⟨z,rfl,hz⟩ := next_up hb hi
  have hw : L.level (source u.val) < L.level (.inr z) := by
    rw [hi,(mem_group.mp hj).1]
    exact Nat.lt_succ_self _
  refine ⟨z,hz,hi.le.trans hl,fun v => ⟨.inl hw,?_⟩⟩
  refine (dist_triangle _ (point L ℓ N j) _).trans (add_le_add hu ?_)
  rw [dist_comm]
  exact (below_near g.regular hb).le.trans (half_le_self (size_pos ..).le)

variable {F J : Evidence (L.State B U)}

structure Request (g : Scene L ℓ N v R o σ) (mask : Issue L s.length → Prop)
    (b₀ : U → B) (Z : Zone (g.mesh mask).balls) (a d : ℕ)
    (u : Query L s.length ℓ N v R o) (J F : Evidence (L.State B U)) : Prop where
  access : Access (Λ := L.region) J ((g.dossier d mask u).known σ b₀ s)
    (g.dossier d mask u).raw (g.dossier d mask u).tree
  top : ∀ j ∈ group L (source u.val) R, L.level j = a →
    ∀ x y, F.code x y → extract b₀ x j = extract b₀ y j
  known : ∀ w : Query L s.length ℓ N v R o, g.Before mask u w.val → L.level (source w.val) ≤ a →
    ¬ Z.use w → (Issue.one σ b₀ s w.val).Adds F

theorem schedule (A : Arena g mask Z a) (ho : g.Order mask D)
    (hr : ∀ u, Z.use u → l < dist Z.z ((g.mesh mask).center u) →
      dist Z.z ((g.mesh mask).center u) ≤ Z.outer + (g.mesh mask).radius u/30 →
      g.Request (s := s) mask b₀ Z a d u J F) :
    Schedule (g.dossier d mask) σ b₀ Z D l J F := by
  constructor
  intro u hu hl he
  have h := hr u hu hl he
  have ha (p : Issue L s.length) (hp : g.Before mask u p) (ht : L.level (source p) ≤ a) :
      available (g.dossier d mask) σ b₀ Z D u F p := by
    let w : Query L s.length ℓ N v R o := ⟨p,hp.query A hu ht he⟩
    by_cases hw : Z.use w
    · exact .inr ⟨w,hp.earlier ho hw,rfl⟩
    exact .inl (h.known w hp ht hw)
  refine ⟨h.access,fun _ he hf => previous ho he hf,?_,?_⟩
  · intro j hj
    have hj' := ((mem_group.mp hj).1.le.trans (A.active _ hu))
    rcases hj'.eq_or_lt with ht|ht
    · exact .inl (h.top j hj ht)
    obtain ⟨z,hz,hz',hv⟩ := mother A (u := u) hj ht
    exact .inr ⟨z,hz,fun v => ha _ (hv v) hz'⟩
  intro p hp
  obtain ⟨hj,hk⟩ := (mem_filter.mp hp).2
  have hm := (mem_group.mp hj).1
  exact ha _ ⟨.inr ⟨hm.symm,hk⟩,(group_dist (ℓ := ℓ) (N := N) hj).trans
    (le_add_of_nonneg_right (size_pos ..).le)⟩ (hm.le.trans (A.active _ hu))

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
