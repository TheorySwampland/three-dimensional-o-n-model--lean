module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Partition

/-! The integer change of coordinates for every open child is a bijection, including arbitrary boundary locations of the parent grid. -/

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

open Recovery.Local (cube mem_cube core)
variable {A : Layout F u u k} {z : Fin k → Site} (h : Cells m t z A)

include h in
theorem interior_iff (j : Fin k) (i : Site) :
    offset m d (z j) + i ∈ selected (pitch m (d+t)) (interior v A j) ↔
      i ∈ selected (pitch m d) (cube v) := by
  rw [mem_selected (S := interior v A j) Metric.isBounded_ball (pitch_pos m (d+t)),
    mem_selected (S := cube v) Metric.isBounded_ball (pitch_pos m d),interior,Metric.mem_ball,
    dist_eq_norm,h.center,h.scale,Local.Grid.point,map_add,smul_add,pitch_offset,
    add_sub_cancel_left,mem_cube,Local.Grid.point,pitch_add,← smul_smul,
    norm_smul_of_nonneg (pitch_pos m t).le,mul_lt_mul_iff_right₀ (pitch_pos m t)]

include h in
theorem interior_sum {G : Type} [AddCommMonoid G] (v : ℝ) (d : ℕ)
    (g : Site → G) (j : Fin k) :
    ∑ i ∈ selected (pitch m (d+t)) (interior v A j), g i =
      ∑ i ∈ selected (pitch m d) (cube v), g (offset m d (z j) + i) := by
  symm
  refine sum_bij (fun i _ => offset m d (z j) + i)
    (fun i hi => (interior_iff h j i).mpr hi) (fun _ _ _ _ e => add_left_cancel e)
    (fun i hi => ?_) (fun _ _ => rfl)
  refine ⟨i - offset m d (z j),?_,add_sub_cancel _ _⟩
  rwa [← interior_iff h j,add_sub_cancel]

include h in
theorem Cells.narrow {B : Layout F q q k} (hb : Cells m t z B) (hv : q ≤ v) (j : Fin k) :
    ‖A.center j‖ + (A.scale j).val*v ≤ v := by
  have hh := B.inside j
  rw [hb.center,hb.scale] at hh
  rw [h.center,h.scale]
  linarith only [hh,mul_le_of_le_one_left (sub_nonneg.mpr hv) (pitch_small m t)]

include h in
theorem child_sum {B : Layout F q q k} (hb : Cells m t z B)
    (hv : q ≤ v) (hv₀ : 0 < v) (hu : v ≤ u)
    {G : Type} [AddCommMonoid G] (d : ℕ) (g : Site → G) :
    ∑ i ∈ selected (pitch m (d+t)) (cube v), g i =
      (∑ j, ∑ i ∈ selected (pitch m d) (cube v), g (offset m d (z j) + i)) +
        ∑ i ∈ selected (pitch m (d+t)) (core v A), g i := by
  rw [partition_cube (h.narrow hb hv) hv₀ hu g (pitch_pos m (d+t))]
  simp only [interior_sum h]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
