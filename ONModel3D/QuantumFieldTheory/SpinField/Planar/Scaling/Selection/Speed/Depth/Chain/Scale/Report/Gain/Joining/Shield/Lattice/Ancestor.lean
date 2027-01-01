module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Cut

/-! A cell above the inner stopping layer uses its mother position at
the observation height. All cells outside that forest are assigned
the same point outside the interface. -/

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

open Critical (mem_box_norm)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem offset)
variable {C h : ℕ}


open Layer.Sensor (children)
open Frontier.Letter.Physical (mother_unique daughter_level)
variable {j' : L.Index} {p : Space}

theorem child_layer (he : j ∈ children L i) : L.level j+1 = L.level i := by
  rcases i with p|z
  · exact (notMem_empty _ he).elim
  obtain ⟨d,_,rfl⟩ := mem_image.mp he
  exact daughter_level z d

theorem child_under (he : j ∈ children L i) : Below L i j := by
  rcases i with p|z
  · exact (notMem_empty _ he).elim
  obtain ⟨d,_,rfl⟩ := mem_image.mp he
  exact Below.daughter _ _

theorem climb (hs : L.Separate) (he : j ∈ children L i)
    (hi : L.level i ≤ L.level j') (hb : Below L j' j) : Below L j' i := by
  have hh := hb.descends
  clear hb
  cases hh with
  | first =>
    have := child_layer he
    omega
  | @step z d hd =>
    rcases i with p|w
    · exact (notMem_empty _ he).elim
    obtain ⟨e,_,hu⟩ := mem_image.mp he
    obtain rfl := mother_unique hs hu
    exact mem_below.mp (mem_filter.mpr ⟨mem_univ _,hd⟩)

open Scene (beyond)

def assigned (L : Layout m) (ℓ N a b : ℕ) (p : Space) (i : L.Index) :=
  if L.level i ≤ a then point L ℓ N i
  else if h : ∃ j, L.level j = b ∧ Below L j i then point L ℓ N h.choose else p

theorem assigned_low (hi : L.level i ≤ a) :
    assigned L ℓ N a b p i = point L ℓ N i := ite_eq_left hi

theorem assigned_far (ha : a ≤ b) (hi : b < L.level i) :
    assigned L ℓ N a b p i = p := by
  have he : ¬ ∃ j, L.level j = b ∧ Below L j i := by
    rintro ⟨j,hj,hb⟩
    exact hi.not_ge (hb.descends.bound.trans hj.le)
  rw [assigned,ite_eq_right (by omega),dite_eq_right he]

theorem assigned_high (hs : L.Separate) (hi : a < L.level i)
    (hj : L.level j = b) (hb : Below L j i) :
    assigned L ℓ N a b p i = point L ℓ N j := by
  have he : ∃ j, L.level j = b ∧ Below L j i := ⟨j,hj,hb⟩
  rw [assigned,ite_eq_right hi.not_ge,dite_eq_left he]
  exact congrArg _ (Descends.unique hs he.choose_spec.2.descends hb.descends
    (he.choose_spec.1.trans hj.symm))

theorem assigned_top (hs : L.Separate) (hi : L.level i = b) :
    assigned L ℓ N a b p i = point L ℓ N i := by
  rcases le_or_gt (L.level i) a with h|h
  · exact assigned_low h
  exact assigned_high hs h hi (.self _ _)

theorem assigned_child (hs : L.Separate) (he : j ∈ children L i)
    (hi : L.level i ≤ b) (hj : a < L.level j) :
    assigned L ℓ N a b p i = assigned L ℓ N a b p j := by
  have ht := child_layer he
  have ha : a < L.level i := by omega
  by_cases h : ∃ z, L.level z = b ∧ Below L z j
  · obtain ⟨z,hz,h⟩ := h
    exact (assigned_high hs ha hz (climb hs he (hi.trans hz.ge) h)).trans
      (assigned_high hs hj hz h).symm
  have hn : ¬ ∃ z, L.level z = b ∧ Below L z i := by
    rintro ⟨z,hz,hb⟩
    exact h ⟨z,hz,hb.trans (child_under he)⟩
  rw [assigned,assigned,ite_eq_right ha.not_ge,ite_eq_right hj.not_ge,dite_eq_right hn,dite_eq_right h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
