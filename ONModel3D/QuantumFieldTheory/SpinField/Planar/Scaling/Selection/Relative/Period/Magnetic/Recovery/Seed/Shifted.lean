module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Flight

/-! The spatial coordinate of each exterior letter determines the integer offsets for all its descendants. -/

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

open Local.Probe (labels)

def placeSite (m d : ℕ) (X : Finset Site) (j : Fin X.card) :=
  offset m d (X.equivFin.symm j).val

theorem forest_union (m : ℕ) (l : ℝ) (d : ℕ) (X : Finset Site) :
    UnionOf (placeSite m d X) (fun _ => crown m l d) (forest m l d X) := by
  intro z
  constructor
  · intro hz
    obtain ⟨⟨i,p⟩,_,rfl⟩ := mem_image.mp hz
    refine ⟨X.equivFin i,_,(tipSite p).property,?_⟩
    change placeSite m d X _ + arrive 0 p = arrive i.val p
    rw [placeSite,Equiv.symm_apply_apply,← arrive_at]
  rintro ⟨j,z,hz,rfl⟩
  obtain ⟨p,rfl⟩ := (crown_iff _).mp hz
  rw [placeSite,← arrive_at]
  exact mem_forest (X.equivFin.symm j) p

theorem tagged_product (K : Reference.Channel (width m) J) (l : ℝ) (d : ℕ)
    (w : Letter.Pattern J) (H : (↥D → J) → Jet ℂ n) (i : Site) :
    tagged K l d w H i = fun z => translated H i z *
      ∏ j, emission K n l d (labels w j) (fun y => z (placeSite m d w.1 j + y)) := by
  funext z
  rw [tagged,likelihood,map_prod]
  refine congrArg (_ * ·) (Fintype.prod_equiv w.1.equivFin _ _ fun j => ?_)
  simp only [labels,placeSite,emission,Equiv.symm_apply_apply,← arrive_at]

theorem zoom_offset (m d : ℕ) (X : Finset Site) (b : ℝ) (j : Fin X.card) :
    b • embed (X.equivFin.symm j).val = (b*pitch m d) • embed (placeSite m d X j) := by
  have ht := pitch_offset m d 0 (X.equivFin.symm j).val
  simp only [Nat.add_zero,show pitch m 0 = 1 by rw [pitch,pow_zero,inv_one],one_smul] at ht
  rw [placeSite,← smul_smul,ht]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
