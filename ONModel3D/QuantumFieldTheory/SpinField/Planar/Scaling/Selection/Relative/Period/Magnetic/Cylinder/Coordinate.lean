module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Scalar

/-! Subtract the stationary detector offset from the finite column.
This is analytic on the same domain as its finitely many cylinder
observations and reads the original stationary variables in every jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder

open Reference Module MvPowerSeries
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (sample sample_mul sample_sum sample_const formal_sub)
open scoped Classical

variable {A E V : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r c : ℕ} {K : Channel c A} {b : Basis (Fin r) ℝ E}
    {P : Pattern A → MvPowerSeries (Fin r) ℝ} {q : Letters A}
    {G : Fin r → MvPowerSeries (Fin r) ℝ}
    (a : StationaryCoordinates K b P q G) (g : Pattern A → V → ℝ)

def coordinate (x : V) (i : Fin r) :=
  Letter.column b a.detector ℝ (fun t => g t x) i - a.offset i

theorem column_analytic {x : V} (hg : ∀ t, AnalyticAt ℝ (g t) x) (i : Fin r) :
    AnalyticAt ℝ (fun y => Letter.column b a.detector ℝ (fun t => g t y) i) x := by
  simp only [Letter.column_apply]
  exact Finset.analyticAt_fun_sum _ fun _ _ => (hg _).mul analyticAt_const

theorem coordinate_analytic {x : V} (hg : ∀ t, AnalyticAt ℝ (g t) x) :
    AnalyticAt ℝ (coordinate a g) x :=
  AnalyticAt.pi (f := fun i y => coordinate a g y i) fun i =>
    (column_analytic a g hg i).sub analyticAt_const

variable (M : ℕ) {y : (Fin r → ℝ) → V}
    (hg : ∀ t, AnalyticAt ℝ (g t) (y 0)) (hy : AnalyticAt ℝ y 0)
    (ht : ∀ t, sample a.drift M (fun z => g t (y z)) =
      reduce a.drift M (subst a.inverse (P t)))

include hg hy ht

theorem column_sample (i : Fin r) :
    sample a.drift M (fun z => Letter.column b a.detector ℝ (fun t => g t (y z)) i) =
      reduce a.drift M (C (a.offset i) + X i) := by
  rw [← a.detected i]
  simp only [Letter.column_apply,Function.comp_apply,map_sum,map_mul,AlgHom.commutes]
  refine (sample_sum a.drift M
    (g := fun v z => g ⟨a.detector.sites,v⟩ (y z) * b.repr (a.detector.test v) i)
    (fun v => ((hg _).comp hy).mul analyticAt_const)).trans ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  have hgp (t) : AnalyticAt ℝ (fun z => g t (y z)) 0 := (hg t).comp hy
  rw [sample_mul a.drift M (hgp _) analyticAt_const,ht,sample_const,
    Algebra.algebraMap_eq_smul_one]

theorem coordinate_sample (i : Fin r) :
    sample a.drift M (fun z => coordinate a g (y z) i) = reduce a.drift M (X i) := by
  have hu : AnalyticAt ℝ (fun z => Letter.column b a.detector ℝ (fun t => g t (y z)) i) 0 :=
    (column_analytic a g hg i).comp hy
  have hh := column_sample a g M hg hy ht i
  unfold coordinate
  rw [sample,formal_sub hu analyticAt_const,map_sub,map_sub]
  rw [sample] at hh
  rw [hh,map_add,c_eq_algebraMap,AlgHom.commutes]
  have he := sample_const a.drift M (a.offset i)
  rw [sample] at he
  rw [he,Algebra.algebraMap_eq_smul_one,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder
end
