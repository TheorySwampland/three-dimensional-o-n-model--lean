module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.MoveTest

/-! Translation of a sheet decision. A vanishing physical displacement
has vanishing cost even along a joint limit of positions and widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction
open QFTInfra.LatticeMaximalCorrelation (shift translate)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {t : ℝ} {I : Type*} {g : Sheet h l j t I}
  {v : ι → Site} {x : Point 2} {W : ι → Reading}

variable {κ : Type*} {m : Filter κ} {φ : κ → ι} {w : κ → Site}

theorem shift_valid {A : Reading} (ha : Valid A) (v : Site) : Valid (shift v A) :=
  ⟨ha.1.comp ((NonGaussian.Threshold.reflected
    NonGaussian.Threshold.free_at_chi).1.stationary v).measurable,fun _ => ha.2 _⟩

theorem shift_loss {A B : Reading} (ha : Valid A) (hb : Valid B) (v : Site) :
    loss vacuum (shift v A) (shift v B) = loss vacuum A B :=
  Stress.Fixed.Construction.Transfer.invariant
    ((NonGaussian.Threshold.reflected NonGaussian.Threshold.free_at_chi).1.stationary v)
    (ha.gap hb).1

theorem moved_score (g : Sheet h l j t I) (F : Decision I)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hφ : Tendsto φ m l) (hw : Tendsto (placement h (j ∘ φ) w) m (𝓝 x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Decision (Annulus t), ∀ᶠ i in m,
      loss vacuum (shift (w i) (g.score F (φ i)))
        (follow x G.test ∘ Window.normalized h (j (φ i))) < ε ∧
      loss vacuum (g.score F (φ i)) (G.lattice h (j (φ i))) < ε := by
  obtain ⟨G,hg⟩ := g.magnetic F _ (half_pos hε)
  have ht := shift_test hν hS (hj.comp hφ) hw G.test
  refine ⟨G,?_⟩
  filter_upwards [hφ.eventually hg,ht.eventually_lt_const (half_pos hε)] with i hi hti
  refine ⟨?_,hi.trans (half_lt_self hε)⟩
  let A := G.lattice h (j (φ i))
  have ha := lattice_valid h hS G (j (φ i))
  have hb : Valid (follow x G.test ∘ Window.normalized h (j (φ i))) := by
    refine ⟨((follow x G.test).continuous.comp
      ((lattice_scaled hS (probeUnit ν S p)).continuous _)).measurable,fun σ => ?_⟩
    exact G.bound _
  have h₁ : loss vacuum (shift (w i) (g.score F (φ i))) (shift (w i) A) < ε/2 := by
    rw [shift_loss (g.valid hS F _) ha]
    exact hi
  exact (triangle (shift_valid (g.valid hS F (φ i)) (w i)) (shift_valid ha (w i)) hb).trans_lt
    ((add_lt_add h₁ hti).trans_eq (add_halves ε))

theorem small_move (g : Sheet h l j t I) (F : Decision I)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hφ : Tendsto φ m l) (hw : Tendsto (placement h (j ∘ φ) w) m (𝓝 0)) :
    Tendsto (fun i => loss vacuum (shift (w i) (g.score F (φ i)))
      (g.score F (φ i))) m (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨G,hg⟩ := moved_score g F hν hS hj hφ hw (half_pos hε)
  filter_upwards [hg] with i hi
  rw [follow_zero] at hi
  have hgap := triangle (μ := vacuum) (shift_valid (g.valid hS F (φ i)) (w i))
    (lattice_valid h hS G (j (φ i))) (g.valid hS F (φ i))
  rw [loss_symm vacuum (G.lattice h (j (φ i))) (g.score F (φ i))] at hgap
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (show 0 ≤ loss vacuum _ _ from integral_nonneg fun _ => abs_nonneg _)]
  exact hgap.trans_lt ((add_lt_add hi.1 hi.2).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
