module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Coupled

/-! Marking a single slot enlarges its translated union by exactly the translated insertion support. -/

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


variable {s₀ : Fin k → Site} {Y : Fin k → Finset Site} {i : Site}

theorem UnionOf.patch (h : UnionOf s₀ Y X) (j : Fin k) (i : Site) (D : Finset Site) :
    UnionOf s₀ (Function.update Y j (Y j ∪ StatisticalMechanics.move i D))
      (X ∪ StatisticalMechanics.move (s₀ j + i) D) := by
  intro z
  rw [mem_union,h z]
  constructor
  · rintro (⟨l,w,hw,rfl⟩|hz)
    · refine ⟨l,w,?_,rfl⟩
      by_cases hi : l = j
      · subst l; rw [Function.update_self]; exact mem_union_left _ hw
      rwa [Function.update_of_ne hi]
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    refine ⟨j,i+w,?_,(add_assoc _ _ _).symm⟩
    rw [Function.update_self]
    exact mem_union_right _ ((StatisticalMechanics.mem_move i w).mpr hw)
  rintro ⟨l,w,hw,rfl⟩
  by_cases hl : l = j
  · subst l
    rw [Function.update_self,mem_union] at hw
    rcases hw with hw|hw
    · exact Or.inl ⟨j,w,hw,rfl⟩
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hw
    right
    change s₀ j + (i + a) ∈ StatisticalMechanics.move _ _
    rw [← add_assoc,StatisticalMechanics.mem_move]
    exact ha
  rw [Function.update_of_ne hl] at hw
  exact Or.inl ⟨l,w,hw,rfl⟩

def patch (j : Fin k) (g : (Site → J) → Jet ℂ n)
    (b : Fin k → (Site → J) → Jet ℂ n) (l : Fin k) (z : Site → J) :=
  (if j = l then g z else 1) * b l z

omit [Fintype J] in
theorem patch_product (j : Fin k) (H : (↥D → J) → Jet ℂ n)
    (b : Fin k → (Site → J) → Jet ℂ n) (i : Site) (z : Site → J) :
    ∏ l, patch j (translated H i) b l (fun y => z (s₀ l + y)) =
      translated H (s₀ j + i) z * ∏ l, b l (fun y => z (s₀ l + y)) := by
  simp only [patch,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true,translated,add_assoc]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
