module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Block

/-! The complete set of balanced digits splits exactly into the occupied cube and its exterior strip. -/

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

open Selection.Return.Local.Digit.Hole (radius)
open Recovery.Local (strip cube mem_cube)
open Stress.Fixed.Construction.Mesh.Root (shiftedCell)
variable {i j : Site} (hv : 0 < v)

theorem strip_iff {x : Point 2} :
    x ∈ strip v D i ↔
      x ∈ shiftedCell (embed i) ∧ ¬(i ∈ D ∧ x-embed i ∈ cube v) := by
  by_cases hi : i ∈ D
  · simp only [strip,hi,ite_true,Set.mem_sdiff,Metric.mem_ball,dist_eq_norm,true_and,mem_cube]
  simp [strip,hi]

include hv in
theorem strip_digit (hz : j ∈ box (radius m d)) :
    offset m d i + j ∈ selected (pitch m d) (strip v D i) ↔
      ¬(i ∈ D ∧ j ∈ selected (pitch m d) (cube v)) := by
  rw [mem_selected (Local.Grid.regular_strip hv D i).bounded (pitch_pos m d),
    strip_iff,block_translate,mem_selected (S := cube v) Metric.isBounded_ball (pitch_pos m d)]
  exact and_iff_right (digit_inside hz i)

include hv in
theorem split_digits (hv' : v ≤ 1/2) (m d : ℕ) (D : Finset Site) (i : Site)
    {G : Type} [AddCommMonoid G] (f : Site → G) :
    ∑ z ∈ box (radius m d), f (offset m d i + z) =
      (if i ∈ D then ∑ z ∈ selected (pitch m d) (cube v), f (offset m d i + z) else 0) +
      ∑ z ∈ selected (pitch m d) (strip v D i), f z := by
  let X := if i ∈ D then selected (pitch m d) (cube v) else ∅
  have hx (z) : z ∈ X ↔ i ∈ D ∧ z ∈ selected (pitch m d) (cube v) := by
    by_cases hi : i ∈ D <;> simp [X,hi]
  have ht : X ⊆ box (radius m d) := fun z hz =>
    cube_digit hv' ((mem_selected (S := cube v) Metric.isBounded_ball (pitch_pos m d)).mp
      ((hx z).mp hz).2)
  rw [← sum_sdiff ht,add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases hi : i ∈ D <;> simp [X,hi]
  refine sum_bij (fun z _ => offset m d i + z) (fun z hz => ?_)
    (fun _ _ _ _ he => add_left_cancel he) (fun z hz => ?_) (fun _ _ => rfl)
  · obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    exact (strip_digit hv hz).mpr (mt (hx z).mpr hn)
  have hh := (mem_selected (Local.Grid.regular_strip hv D i).bounded (pitch_pos m d)).mp hz
  obtain ⟨y,hy,rfl⟩ := digit_cover (strip_iff.mp hh).1
  exact ⟨y,mem_sdiff.mpr ⟨hy,mt (hx y).mp ((strip_digit hv hy).mp hz)⟩,rfl⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
