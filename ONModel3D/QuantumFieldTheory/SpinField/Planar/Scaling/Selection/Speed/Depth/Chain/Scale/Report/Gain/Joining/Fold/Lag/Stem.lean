module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Response

/-! The inserted numerator uses one small box and only the marked letters.
Each reference uses its own two sites on the original axis. Enlarging either
support does not change the measured series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Reference Finset PowerSeries WordJet
open Survey (Index axis)
open scoped Classical

variable {A X : Type} (j : ℕ) (w : List Signal.Mark) (m : Fin 2 → A → ℝ)

def sites : Finset Site :=
  box (j^2) ∪ univ.image (fun i : Index w => (w.get i).1)

theorem central : box (j^2) ⊆ sites j w := subset_union_left

theorem pinned (i : Index w) : (w.get i).1 ∈ sites j w :=
  mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

def core : (↥(sites j w) → A) → (↥(box (j^2)) → A) :=
  Meet.Reading.project (central j w)

def product (a : ↥(sites j w) → A) : ℝ :=
  ∏ i : Index w, m (w.get i).2.2 (a ⟨(w.get i).1,pinned j w i⟩)

def pairSites (d : ℕ) : Finset Site := {0,axis d}

def pairTest (d : ℕ) (a : ↥(pairSites d) → A) : ℝ :=
  m 0 (a ⟨0,by simp [pairSites]⟩) * m 0 (a ⟨axis d,by simp [pairSites]⟩)

theorem product_restrict (a : Site → A) :
    product j w m ((sites j w).restrict a) =
      ∏ i : Index w, m (w.get i).2.2 (a (w.get i).1) := rfl

theorem pair_restrict (d : ℕ) (a : Site → A) :
    pairTest m d ((pairSites d).restrict a) = m 0 (a 0) * m 0 (a (axis d)) := rfl

variable [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ}
    {b : ℕ} (K : Channel b A) (Y : Signal.Mark → ℕ × Finset Site)

theorem reference_read (h : TreeJet.Consistent U s n) (i : Index w) :
    Profile.test U s n (pairTest m (w.get i).2.1) =
      Profile.test U s n (Survey.reference K Y m w i) := by
  have hi : pairSites (w.get i).2.1 ⊆ Survey.sites K Y w := by
    refine Subset.trans ?_ (Survey.included K Y w i)
    simp [pairSites,Survey.support]
  exact h hi _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
