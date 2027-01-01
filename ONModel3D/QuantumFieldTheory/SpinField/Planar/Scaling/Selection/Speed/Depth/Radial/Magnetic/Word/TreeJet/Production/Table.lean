module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Broad

/-! At a fixed layer, read the law of the finite cylinder directly from the given response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ} {x : X}
    {m t H : ℕ} {K : Channel (width m) A} {S : Finset Site} {u : Site}

def Baseline (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) :=
  (∀ S w, 0 < Selection.Path.origin (U n S w s)) ∧
  ∀ S, ∑ w, Selection.Path.origin (U n S w s) = 1

theorem origin (P : FormalMultilinearSeries ℝ X ℝ) (x : X) :
    coeff 0 (Profile.ray P x) = Selection.Path.origin P := by
  rw [Profile.ray,coeff_mk]
  exact congrArg (P 0) (Subsingleton.elim _ _)

def table (h : Baseline U s n) (S : Finset Site) (x : X) : Model (↥S → A) where
  weight w := Profile.ray (U n S w s) x
  positive w := by rw [origin]; exact h.1 S w
  total := by simp only [origin,h.2]

variable (h : Baseline U s n)

theorem table_raw (F : (↥S → A) → ℝ) :
    (table h S x).raw F = Profile.test U s n F x := by
  simp only [Model.raw,Model.law,Profile.test,table,mul_comm]

theorem table_mass (F : (↥S → A) → ℝ) :
    (table h S x).mass F = Profile.base (Profile.test U s n F) := by
  rw [← Model.raw_zero,table_raw,Profile.base,Profile.test_zero,Profile.test_zero]

theorem table_density (F : (↥S → A) → ℝ) :
    (table h S x).density F = Profile.unitSeries (Profile.test U s n F) x := by
  rw [Model.density,table_mass,table_raw,Profile.unitSeries]

theorem table_price (P : Kernel (↥S → A) I) (k p : ℕ) :
    (table h S x).price P k p = Survey.sparseCost P.prob U s n x k p := by
  simp only [Model.price,moment,Survey.sparseCost,Model.charge,Model.tilt,table_density,table_mass]

def channel (K : Channel (width m) A) (a : inputs K (Survey.ring u H) t ⊆ S) :
    Kernel (↥S → A) (↥(Survey.ring u H) → A) where
  prob y o := Survey.circle K a o y
  nonneg y o := ((rows K _ _ (project a y)).positive o).le
  total y := (rows K _ _ (project a y)).total

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
