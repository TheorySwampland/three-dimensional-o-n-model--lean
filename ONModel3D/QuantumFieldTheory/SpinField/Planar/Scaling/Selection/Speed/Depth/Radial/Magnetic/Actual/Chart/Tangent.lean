module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Experiment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior.Build

/-! The stationary experiment already measures zero first variation of
the detector drift. Its word identification supplies the second
linear normalization without a second inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart

open Finset Module Reference Meet Meet.Posterior MvPowerSeries Reference.Substitution
open UniqueCFT.Rigidity.Approx (letter counts coeff_taylor)
open scoped Classical

variable {A ι X : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {r : Row B X} {D : Detector A X} {b : Basis ι ℝ X}

theorem first_component (b : Basis ι ℝ X) (P : FormalMultilinearSeries ℝ X X) (i j : ι) :
    coeff (Finsupp.single j 1) (components b P i) = b.repr (first P (b j)) i := by
  have he : (Finsupp.single j 1 : ι →₀ ℕ).degree = 1 := Finsupp.degree_single _ _
  rw [components,coordinate,coeff_taylor _ he]
  have hw : (univ.filter fun w : Fin 1 → ι => counts w = Finsupp.single j 1) =
      {(fun _ => j)} := by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_singleton,counts,Fin.sum_univ_one]
    constructor
    · intro h
      have hj : w 0 = j := by
        by_contra hn
        have hh := DFunLike.congr_fun h (w 0)
        simp [hn] at hh
      exact funext fun i => (congrArg w (Subsingleton.elim i 0)).trans hj
    rintro rfl
    rfl
  rw [hw,sum_singleton]
  have hv : b.equivFunL.symm.toContinuousLinearMap ∘ letter (fun _ : Fin 1 => j) =
      fun _ => b j := funext fun _ => _root_.Basis.equivFun_symm_single b j
  change b.repr (P 1 (b.equivFunL.symm.toContinuousLinearMap ∘ letter (fun _ : Fin 1 => j))) i = _
  rw [hv]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A} {k : ℕ}
    {K : Channel k A} {p : Letter.Pattern A → MvPowerSeries ι ℝ}

theorem tangent (h : Letter.Experiment K b D p q)
    (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0) (hp : words b q r = p) :
    ∀ x, first (r.forward (D.pull K)) x = x := by
  have he := step b h.fixed hd
  rw [hp] at he
  have ht (j : ι) : first (r.forward (D.pull K)) (b j) = b j := by
    apply b.repr.injective
    ext i
    rw [← first_component,← he,Letter.step,map_add,Letter.first_read (Letter.force K b D p i) j,h.flat,
      add_zero,← Layer.Word.identity_component b i,first_component,first_apply,
      FormalMultilinearSeries.id_apply_one]
  exact fun x => DFunLike.congr_fun (b.ext
    (f₁ := (first (r.forward (D.pull K))).toLinearMap) (f₂ := LinearMap.id) ht) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart
end
