module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Limit

/-! The finite magnetic column opens exactly after restricting to an actual arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear

open Module Filter Residue
open Residue.Depth (Sample Opening input input_coeff)
open FormalMultilinearSeries (pi)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ X V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ}

/-- Form the finite column with the linear analytic kernel centered at the limiting laws. -/
def sample (b : Basis ι ℝ X) (laws : Fin n → MvPowerSeries ι ℂ)
    (x : σ → Fin n → FormalMultilinearSeries ℝ X ℝ) (L : (Fin n → ℝ) →L[ℝ] V) :
    Sample ι σ V where
  count := n
  laws := laws
  actual := fun s i => Fixed.word b (x s i)
  kernel := L.fpowerSeries (fun i => (MvPowerSeries.constantCoeff (laws i)).re)
  radius := by simp

/-- A linear column agrees at every order with reading the formal real row on the arc. -/
theorem read (b : Basis ι ℝ X) (laws : Fin n → MvPowerSeries ι ℂ)
    (x : σ → Fin n → FormalMultilinearSeries ℝ X ℝ) (L : (Fin n → ℝ) →L[ℝ] V)
    (v : FormalMultilinearSeries ℝ ℝ X) (hv : v 0 = 0) (a : Terminal.Arc ι)
    (ha : IsLocalHom a) (hr : Fixed.Represents a (Fixed.chart b v)) (s : σ) (k : ℕ) :
    (sample b laws x L).read a ((sample b laws x L).actual s) k =
      ((L.compFormalMultilinearSeries (pi (x s))).comp v).coeff k := by
  let q (i : Fin n) := Fixed.word b (x s i)
  let c (i : Fin n) := (MvPowerSeries.constantCoeff (laws i)).re
  change (Path.substitute (L.fpowerSeries c) c (input a q)).coeff k = _
  rw [substitute_coeff, Restriction.linear_coeff]
  congr 1
  rw [input_coeff]
  funext i
  change (PowerSeries.coeff k (a (Fixed.word b (x s i)))).re = _
  rw [word_coeff b (x s i) v hv a ha hr, Complex.ofReal_re,
    Restriction.comp_coeff, Restriction.comp_coeff, Finset.sum_apply]
  rfl

/-- The actual entries of the sample are the complexified finite lattice words. -/
theorem word_actual {A Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Basis ι ℝ Y) (laws : Fin n → MvPowerSeries ι ℂ)
    (u : ℤ → Reference.Expansion σ A Y) (j : ℕ) (patterns : Fin n → Letter.Pattern A)
    (L : (Fin n → ℝ) →L[ℝ] V) (s : σ) (i : Fin n) :
    (sample b laws (fun s i => (u (-(j : ℤ))) (patterns i).1 (patterns i).2 s) L).actual s i =
      MvPowerSeries.map (algebraMap ℝ ℂ) (Layer.Word.series b u s (-(j : ℤ)) (patterns i)) := rfl

/-- Exact agreement after the finite mask supplies the opening on every visiting sequence. -/
theorem opening {Ω R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {l : Filter σ} {N : σ → ℕ} {count : ℕ → ℕ → ℕ}
    {layer : σ → ℕ → FormalMultilinearSeries ℝ X V}
    (b : Basis ι ℝ X) (S : Meet.Weight.Space Ω V R)
    (laws : ∀ D j, Fin (count D j) → MvPowerSeries ι ℂ)
    (x : ∀ D j, σ → Fin (count D j) → FormalMultilinearSeries ℝ X ℝ)
    (L : ∀ D j, (Fin (count D j) → ℝ) →L[ℝ] V)
    (hmask : ∀ (D j : ℕ) s, (S.mask D).compFormalMultilinearSeries (layer s j) =
      (L D j).compFormalMultilinearSeries (pi (x D j s))) :
    Opening l b (fun D j => sample b (laws D j) (x D j) (L D j)) N S layer := by
  intro v hv a ha hr k D τ _ _
  refine tendsto_const_nhds.congr fun j => ?_
  rw [read b (laws D j) (x D j) (L D j) v hv a ha hr, ← hmask, Restriction.linear_coeff, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Linear
end
