module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Flux

/-! The simultaneous permutation acts on all regular tests,
preserves the span of translation differences, and commutes with
both the full block sum and the posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)
    [Nonempty A] (hk : K.push q = q)
open Reading.Orbit renaming weight → stageWeight

theorem operator_regular (g : Γ) (h : regular hk) : U.operator g h.val ∈ regular hk := by
  refine ⟨LocalTest.of_summable ?_ (fun k => ?_),fun p => ?_⟩
  · simp_rw [U.operator_localize hk]
    exact ((U.operator g).continuous.tendsto _).comp h.property.1.1
  · change Summable (fun n => stageWeight k n *
      ‖(source hk).slice cubes n (U.operator g h.val)‖)
    simp_rw [U.operator_slice hk,U.operator_norm]
    exact slice_summable hk h k
  · rw [memLp_iff,eLpNorm_congr_ae (U.operator_ae g h.val),
      eLpNorm_comp_measurePreserving (Lp.memLp h.val).aestronglyMeasurable (U.preserves g)]
    exact h.property.2 p

def onTest (g : Γ) : Module.End ℝ (regular hk) :=
  (U.operator g).toLinearMap.restrict fun f hf => U.operator_regular hk g ⟨f,hf⟩

theorem onTest_apply (g : Γ) (h : regular hk) :
    (U.onTest hk g h).val = U.operator g h.val := rfl

theorem onTest_one (h : regular hk) : U.onTest hk 1 h = h :=
  Subtype.ext (U.operator_one _)

theorem onTest_mul (g l : Γ) (h : regular hk) :
    U.onTest hk (g*l) h = U.onTest hk g (U.onTest hk l h) :=
  Subtype.ext (U.operator_mul _ _ _)

theorem onTest_mean (g : Γ) (h : regular hk) :
    average hk (U.onTest hk g h) = average hk h :=
  U.operator_mean hk g h.val

theorem onTest_shift (hh : Homogeneous q) (g : Γ) (u : Site) (h : regular hk) :
    U.onTest hk g (shiftMap hk hh u h) =
      shiftMap hk hh (U.site g u) (U.onTest hk g h) :=
  Subtype.ext (U.operator_shift hh g u h.val)

theorem onTest_block (hh : Homogeneous q) (g : Γ) (h : regular hk) :
    U.onTest hk g (block hk hh h) = block hk hh (U.onTest hk g h) := by
  rw [block_sum,block_sum,map_sum]
  exact Fintype.sum_equiv (U.index g m) _ _ fun d => U.onTest_shift hk hh g d.val h

theorem onTest_flux (g : Γ) (hh : Homogeneous q) {h : regular hk}
    (hf : h ∈ flux hk hh) : U.onTest hk g h ∈ flux hk hh := by
  suffices flux hk hh ≤ Submodule.comap (U.onTest hk g) (flux hk hh) from this hf
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u,f,rfl⟩
  change U.onTest hk g (shiftMap hk hh u f - f) ∈ flux hk hh
  rw [map_sub,U.onTest_shift]
  exact flux_mem hk hh (U.site g u) (U.onTest hk g f)

variable {hk} (e : Estimates hk)

theorem onTest_unit (g : Γ) : U.onTest hk g (unitTest e) = unitTest e :=
  Subtype.ext (U.operator_unit _)

theorem onTest_reverse (g : Γ) (h : regular hk) :
    U.onTest hk g (LocalTest.reverse e h) = LocalTest.reverse e (U.onTest hk g h) :=
  Subtype.ext (U.operator_step hk _ _).symm

theorem onTest_advance (hh : Homogeneous q) (g : Γ) (h : regular hk) :
    U.onTest hk g (advance hh e h) = advance hh e (U.onTest hk g h) := by
  rw [advance,LinearMap.comp_apply,LinearMap.comp_apply,U.onTest_reverse,U.onTest_block]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
end
