module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Limit
import ONModel3D.StatisticalMechanics.Cylinder
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The full posterior of a block channel on the cubic lattice.
Every finite projection is the prescribed matrix, independently of
the exhaustion. Both constants and total expectations are kept. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open Reference Finset MeasureTheory Filter
open scoped Classical Topology

/-- The trivial initial report, followed by centered integer cubes. -/
def cubes : Exhaustion where
  box := fun n => Nat.casesOn n ∅ QFTModel.ONModel3D.box
  start := rfl
  increase := monotone_nat_of_le_succ (by
    intro n
    cases n with
    | zero => exact empty_subset _
    | succ n => exact StatisticalMechanics.PhaseDiagram.Pressure.box_succ n)
  cover S := by
    obtain ⟨n,h⟩ := (StatisticalMechanics.eventually_subset_box S).exists
    exact ⟨n+1,h⟩

namespace Reverse

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Tests A E} {p q : Letters A} {b : ℕ} {K : Channel b A}
    (Q : Sample B q) (hk : K.push q = p)

include hk in
theorem positive : ∀ S x, 0 < entries p S x := by
  obtain ⟨κ,hκ,h⟩ := K.positive
  subst p
  exact Reading.positive (K.lower q hκ.le h) hκ

def posterior : E →L[ℝ] Hilbert p :=
  Classical.choose (exists_predictor Q cubes hk (positive hk))

theorem convergence (f : E) :
    Tendsto (fun n => stage Q K p (cubes.box n) f) atTop (𝓝 (posterior Q hk f)) :=
  Classical.choose_spec (exists_predictor Q cubes hk (positive hk)) f

theorem norm (f : E) : ‖posterior Q hk f‖ ≤ ‖Q.embed f‖ :=
  le_of_tendsto (convergence Q hk f).norm
    (Eventually.of_forall fun n => stage_norm Q hk (positive hk) (cubes.box n) f)

theorem constant : posterior Q hk B.one = (Hilbert.tests p).one :=
  tendsto_nhds_unique (convergence Q hk B.one)
    (tendsto_const_nhds.congr fun _ => (stage_one Q hk (positive hk) _).symm)

theorem expectation (f : E) :
    (Hilbert.sample p (positive hk)).law (posterior Q hk f) = Q.law f := by
  let R := Hilbert.sample p (positive hk)
  refine tendsto_nhds_unique (R.law.continuous.continuousAt.tendsto.comp
    (convergence Q hk f)) ?_
  exact tendsto_const_nhds.congr fun _ => (stage_law Q hk (positive hk) _ f).symm

theorem project (S : Finset Site) (f : E) :
    (Hilbert.sample p (positive hk)).localize S (posterior Q hk f) = stage Q K p S f := by
  let R := Hilbert.sample p (positive hk)
  refine tendsto_nhds_unique ((R.localize S).continuous.continuousAt.tendsto.comp
    (convergence Q hk f)) (tendsto_const_nhds.congr' ?_)
  obtain ⟨n,hn⟩ := cubes.cover S
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (localize Q R hk (hn.trans (cubes.increase hm)) f).symm

theorem report (S : Finset Site) (y : ↥S → A) (f : E) :
    (Hilbert.sample p (positive hk)).average S y (posterior Q hk f) =
      average K q S Q y f := by
  let R := Hilbert.sample p (positive hk)
  have he := R.average_residual S (posterior Q hk f) y
  rw [map_sub,← R.localize_apply,project Q hk,stage,box_apply,
    R.average_expand (show S ⊆ S from le_rfl)] at he
  exact sub_eq_zero.mp he

theorem residual (S : Finset Site) (f : E) :
    ‖stage Q K p S f - posterior Q hk f‖^2 =
      ‖posterior Q hk f‖^2 - ‖stage Q K p S f‖^2 := by
  have he := (Hilbert.sample p (positive hk)).pythagoras S (posterior Q hk f)
  rw [project Q hk] at he
  exact he

theorem refinement {S T : Finset Site} (h : S ⊆ T) (f : E) :
    ‖stage Q K p T f - posterior Q hk f‖ ≤ ‖stage Q K p S f - posterior Q hk f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [residual,residual]
  refine sub_le_sub le_rfl (sub_nonneg.mp ?_)
  rw [← difference Q hk (positive hk) h]
  exact sq_nonneg _

/-- The limit is unchanged for every cofinal system of reports. -/
theorem cofinal (L : Exhaustion) (f : E) :
    Tendsto (fun n => stage Q K p (L.box n) f) atTop (𝓝 (posterior Q hk f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (convergence Q hk f) ε hε).exists
  obtain ⟨m,hm⟩ := L.cover (cubes.box n)
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [dist_eq_norm] at hn ⊢
  exact (refinement Q hk (hm.trans (L.increase hj)) f).trans_lt hn

end Reverse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
