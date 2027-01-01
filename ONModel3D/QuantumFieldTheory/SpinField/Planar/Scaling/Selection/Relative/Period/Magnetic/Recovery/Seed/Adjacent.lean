module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Coupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Grid

/-! Combine one aperture and a family of private descendants in a common lattice frame. -/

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

theorem UnionOf.head (h : UnionOf s₀ Y X) (i : Site) (D : Finset Site) :
    UnionOf (Fin.cons i s₀) (Fin.cons D Y) (X ∪ StatisticalMechanics.move i D) := by
  intro z
  rw [mem_union,h z]
  constructor
  · rintro (⟨j,w,hw,rfl⟩|hz)
    · exact ⟨j.succ,w,by simpa using hw,by simp⟩
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    exact ⟨0,w,hw,rfl⟩
  rintro ⟨j,w,hw,rfl⟩
  cases j using Fin.cases with
  | zero => exact Or.inr ((StatisticalMechanics.mem_move i w).mpr hw)
  | succ j => exact Or.inl ⟨j,w,by simpa using hw,by simp⟩

variable {Q : Probes n F q}
    (p : Full.Chart η P R) (g₀ : Full.Chart η Q R) (hr : Initial.Place.Invariant F R)
    (hq₀ : 0 < q)
    {A : Layout F q u (k+1)} {a₀ : ℝ} {c₀ : Fin k → ℝ}
    {H : (↥D → J) → Jet ℂ n} {V : Values n (Mass F q)}

include p g₀ hr hq₀ in
theorem adjacent (hd : GridLaw F e)
    (hf : A.center 0 = e • embed i) (hg : (A.scale 0).val * a₀ = e)
    (hc : ∀ j, A.center j.succ = e • embed (s₀ j))
    (hs : ∀ j, (A.scale j.succ).val * c₀ j = e)
    (he : UnionOf s₀ Y X)
    (b : Fin k → (Site → J) → Jet ℂ n) (w : Fin k → Values n (Mass F q))
    (hw : ∀ j, Displays η hA hq U Q (c₀ j) (Y j) (b j) (w j))
    (hV : Displays η hA hq U Q a₀ D (fun z => H (D.restrict z)) V) :
    Displays η hA hq U P e (X ∪ StatisticalMechanics.move i D)
      (fun z => translated H i z * ∏ j, b j (fun t => z (s₀ j + t)))
      (multiply n (A.product η hA hq) (Fin.cons V w)) := by
  refine Displays.stack p g₀ hr hq₀ hq (c₀ := Fin.cons a₀ c₀) hd ?_ ?_ (he.head i D)
    (Fin.cons (fun z => H (D.restrict z)) b) (Fin.cons V w) ?_ ?_
  · intro j
    cases j using Fin.cases with
    | zero => exact hf
    | succ j => simpa using hc j
  · intro j
    cases j using Fin.cases with
    | zero => exact hg
    | succ j => simpa using hs j
  · intro j
    cases j using Fin.cases with
    | zero => exact hV
    | succ j => simpa using hw j
  intro z
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_succ,Fin.cons_zero]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
