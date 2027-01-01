module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Descend

/-! The balanced residue of every fine site belongs strictly inside the half-open coarse cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

variable {hA : 1 ≤ F.protect} {hq : q < 1/2} {U : Values n (J → Mass F q)}
    {e : ℝ} {f g : (Site → J) → Jet ℂ n} {x y : Values n (Mass F u)}
    {C : Layout F q u X.card}

open Recovery.Local (Window Margin)
open Recovery.Local.Grid (selected mem_selected)
open Flow.Slot (scale Room)
open Filter
variable {Q : Probes n F q} {γ : ℝ} {r : Room F q η γ}
    {H : (↥D → J) → Jet ℂ n} {p : ℕ}

open Stress.Fixed.Construction.Mesh.Root (shiftedCell)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Selection.Return.Local.Digit.Hole (radius width_radius ancestor residue residue_mem)
open Recovery.Local (cell_iff in_cell cube mem_cube)

theorem block_translate (m d : ℕ) (y z : Site) :
    Local.Grid.point (pitch m d) (offset m d y + z) - embed y =
      Local.Grid.point (pitch m d) z := by
  have ht := pitch_offset m d 0 y
  simp only [Nat.add_zero,show pitch m 0 = 1 by rw [pitch,pow_zero,inv_one],one_smul] at ht
  rw [Local.Grid.point,map_add,smul_add,ht,add_sub_cancel_left]
  rfl

theorem digit_inside {z : Site} (hz : z ∈ box (radius m d)) (y : Site) :
    Local.Grid.point (pitch m d) (offset m d y + z) ∈ shiftedCell (embed y) := by
  apply in_cell (le_refl (1/2 : ℝ))
  rw [Metric.mem_ball,dist_eq_norm,block_translate,Local.Grid.point,
    norm_smul_of_nonneg (pitch_pos m d).le,embed_norm]
  have hm : (0:ℝ) < width m := by exact_mod_cast width_pos m
  have hw := congrArg (fun x : ℕ => (x:ℝ)) (width_radius m d)
  have hh : (width (radius m d):ℝ) = 2*(radius m d:ℝ)+1 := by simp [width]
  rw [hh,Nat.cast_pow] at hw
  rw [pitch,inv_mul_lt_iff₀ (pow_pos hm d)]
  linarith only [hw,Critical.mem_box_norm.mp hz]

theorem digit_cover {i y : Site}
    (hi : Local.Grid.point (pitch m d) i ∈ shiftedCell (embed y)) :
    ∃ z ∈ box (radius m d), offset m d y + z = i := by
  have he : offset m d (ancestor m d i) + residue m d i = i := by
    rw [offset,residue,add_sub_cancel]
  have hc := digit_inside (residue_mem m d i) (ancestor m d i)
  rw [he] at hc
  have ha := (cell_iff.mp hi).symm.trans (cell_iff.mp hc)
  exact ⟨_,residue_mem m d i,by rwa [ha]⟩

theorem cube_digit {z : Site} (hv : v ≤ 1/2)
    (hz : Local.Grid.point (pitch m d) z ∈ cube v) : z ∈ box (radius m d) := by
  have ht : Local.Grid.point (pitch m d) z ∈ shiftedCell (embed 0) := by
    apply in_cell (i := 0) hv
    rwa [map_zero]
  obtain ⟨w,hw,he⟩ := digit_cover ht
  rw [offset,smul_zero,zero_add] at he
  exact he ▸ hw


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
