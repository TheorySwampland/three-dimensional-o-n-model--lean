module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Arena
import Mathlib.Tactic.Linarith

/-! The true chart supplies both a wall of raw spins and a guard on
all cells at or below the first usable generation. -/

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

namespace Arena

variable (A : Arena g mask Z a)
    {H : Layer.Board L.region (L.letter B U)}
    {P : Station H (panel σ b₀ s (g.dossier d mask))}

theorem item (g : Scene L ℓ N v R o σ) (u : Query L s.length ℓ N v R o)
    (v' : Sweep.Status) :
    ((panel σ b₀ s (g.dossier d mask)).item u v').pins ⊆
      neighborhood (patch L ℓ (source u.val) R) := by
  have hh : ((panel σ b₀ s (g.dossier d mask)).one u).pins ⊆
      neighborhood (patch L ℓ (source u.val) R) := by
    change (Issue.one σ b₀ s u.val).pins ⊆ _
    rw [Issue.one_pins]
    exact ((g.fits (d := d) (mask := mask) u).below _
      ((g.dossier d mask u).contains (g.dossier d mask u).root)).trans (subset_neighborhood _)
  cases v'
  · exact empty_subset _
  · exact hh
  · exact hh
  · exact Subset.rfl
  exact Subset.rfl

theorem close (g : Scene L ℓ N v R o σ) (u : Query L n ℓ N v R o) {mask : Issue L n → Prop} :
    (R+2:ℝ)*size m ℓ N (L.level (source u.val)) ≤ (g.mesh mask).radius u/30 := by
  have hr : 100 ≤ (R:ℝ) := by exact_mod_cast g.big
  have h := mul_le_mul_of_nonneg_right hr (size_pos m ℓ N (L.level (source u.val))).le
  have hp := (g.mesh mask).wide u
  change 5000*(R*size m ℓ N (L.level (source u.val))) ≤ (g.mesh mask).radius u at hp
  linarith only [hp,h,size_pos m ℓ N (L.level (source u.val))]

include A

theorem margin {S : Finset Site}
    (hi : ∀ i ∈ S, dist Z.z (loc m ℓ N i) < Z.outer) :
    neighborhood S ⊆ L.region := by
  intro j hj
  obtain ⟨i,hu,he⟩ := neighbor_near (m := m) (ℓ := ℓ) (N := N) hj
  exact g.inside _ (A.admissible ((dist_triangle _ _ _).trans (add_le_add (hi i hu).le he)))

def position (P : Station H (panel σ b₀ s (g.dossier d mask)))
    (hp : ∀ u, P.source u = source u.val)
    (c : L.Index → Space) (hc : ∀ i, L.level i ≤ a → c i = point L ℓ N i) :
    Position P Z where
  cell := c
  spin := loc m ℓ N
  bound u hu := (congrArg c (hp u)).trans (hc _ (A.active _ hu))
  pins u _ v' i hi := by
    have hh := collar_dist (N := N) (item g u v' hi)
    exact hh.le.trans ((close g u (mask := mask)).trans (by
      change (g.mesh mask).radius u / 30 ≤ (g.mesh mask).radius u / 3
      have hu := (g.mesh mask).balls.positive u
      change 0 < (g.mesh mask).radius u at hu
      linarith only [hu]))
  bulk u hu _ _ he j hj := by
    apply he
    rw [hc _ ((forest_level hj).trans (A.active _ hu))]
    have h := forest_dist (ℓ := ℓ) (N := N) g.regular hj
    have hh := close g u (mask := mask)
    change dist (point L ℓ N (source u.val)) _ ≤ (g.mesh mask).radius u/3
    have hz : 0 < (g.mesh mask).radius u := (g.mesh mask).balls.positive u
    linarith only [h,hh,hz,size_pos m ℓ N (L.level (source u.val))]
  margin _ _ hi := A.margin hi
  terminal S _ hi j hj _ := by
    obtain ⟨i,hu,he⟩ := neighbor_near (m := m) (ℓ := ℓ) (N := N) hj
    obtain ⟨p,hp,hj⟩ := A.pixel_at ((dist_triangle _ _ _).trans (add_le_add (hi i hu).le he))
    let u : Query L s.length ℓ N v R o := ⟨.inl p,hp⟩
    refine ⟨i,hu,u,A.pixels _ _,hj,?_,?_⟩
    all_goals
      apply le_trans _ (close g u (mask := mask))
      have h : j ∈ patch L ℓ (source u.val) R :=
        mem_patch.mpr ⟨_,group_self _ _ _,by rw [g.reads p (g.covered hp)] at hj; exact hj⟩
    · change dist (point L ℓ N (source u.val)) _ ≤ _
      refine (dist_triangle _ (loc m ℓ N j) _).trans ?_
      rw [dist_comm (loc m ℓ N j)]
      linarith only [patch_dist (N := N) h,he,tick_le_size m ℓ N (L.level (source u.val))]
    exact (collar_dist (N := N) (subset_neighborhood _ h)).le

end Arena

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
