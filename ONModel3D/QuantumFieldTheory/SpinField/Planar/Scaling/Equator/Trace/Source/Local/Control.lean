module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Strain

/-! Entrywise estimates on the translated part of a signed tensor
probe. Its constant contact is unchanged by translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe

open Critical NonGaussian MeasureTheory Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

def entryShift (P : Probe) (u : Site) (i j : Fin 3) : Observable :=
  move (-u) (P.2 i j) - P.2 i j

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (u : Site) (B : ℝ) (P : Probe) : Prop :=
  ∀ i j, size ν (entryShift P u i j) ≤ B

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Site}
    {P Q : Probe} {B C : ℝ}

theorem continuous_entryShift (P : Probe) (u : Site) (i j : Fin 3) :
    Continuous (entryShift P u i j) :=
  (continuous_move (P.2 i j).continuous _).sub (P.2 i j).continuous

theorem Bound.modulus (h : Bound ν u B P) : modulus ν P u ≤ 9 * B := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j).trans_eq ?_
  norm_num
  ring

theorem Bound.sum {ι : Type*} (s : Finset ι) (F : ι → Probe)
    (h : ∀ t, Bound ν u B (F t)) : Bound ν u (s.card * B) (∑ t ∈ s, F t) := by
  intro i j
  have he : entryShift (∑ t ∈ s, F t) u i j =
      fun σ => ∑ t ∈ s, entryShift (F t) u i j σ := by
    funext σ
    simp only [entryShift, Prod.snd_sum, Finset.sum_apply, Pi.sub_apply, move, Function.comp_apply,
      ContinuousMap.sum_apply, Finset.sum_sub_distrib]
  rw [he]
  exact (size_sum s _ (fun t => continuous_entryShift (F t) u i j)).trans
    ((Finset.sum_le_sum fun t _ => h t i j).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

theorem Bound.sub (h : Bound ν u B P) (h' : Bound ν u C Q) : Bound ν u (B + C) (P - Q) := by
  intro i j
  have he : entryShift (P - Q) u i j = fun σ =>
      entryShift P u i j σ + (-1) * entryShift Q u i j σ := by
    funext σ
    simp only [entryShift, Prod.snd_sub, Pi.sub_apply, move, Function.comp_apply,
      ContinuousMap.sub_apply]
    ring
  rw [he]
  have hp : MemLp (entryShift P u i j) 2 ν.toMeasure :=
    (continuous_entryShift P u i j).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hq : MemLp (fun σ => (-1) * entryShift Q u i j σ) 2 ν.toMeasure :=
    (continuous_const.mul (continuous_entryShift Q u i j)).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine (Current.Lattice.Net.Assemble.size_add hp hq).trans (add_le_add (h i j) ?_)
  rw [Current.Lattice.Net.Assemble.size_mul, abs_neg, abs_one, one_mul]
  exact h' i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Probe
end
