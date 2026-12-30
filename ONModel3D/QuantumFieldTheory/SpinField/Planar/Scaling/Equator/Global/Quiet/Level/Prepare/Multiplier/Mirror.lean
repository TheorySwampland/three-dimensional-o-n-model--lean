module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A half turn around the edge carries a plane trace to a trace on the
opposite side. The proof uses the symmetry of the time window, so no
assumption on the behavior of the trace under reflection is needed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Real
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (space)
open Recovery.Plane.Embedding (pull)
open Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Reading (event)
open scoped Matrix ContDiff Topology

private def reverseFun (p : Plane) : Plane := WithLp.toLp 2 ![p 0,-p 1]

private theorem reverse_twice (p : Plane) : reverseFun (reverseFun p) = p := by
  ext i
  fin_cases i <;> simp [reverseFun]

/-- Reflection in the line containing the edge. -/
def reversePlane : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := reverseFun
      invFun := reverseFun
      left_inv := reverse_twice
      right_inv := reverse_twice
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [reverseFun,PiLp.add_apply,add_comm]
      map_smul' := fun c p => by
        ext i
        fin_cases i <;> simp [reverseFun,PiLp.smul_apply] }

theorem reversePlane_zero (p : Plane) : reversePlane p 0 = p 0 := by
  unfold reversePlane reverseFun
  rfl

theorem reversePlane_one (p : Plane) : reversePlane p 1 = -p 1 := by
  unfold reversePlane reverseFun
  rfl

theorem tiltMatrix_neg_pi (y : Point 2) :
    event (tiltMatrix (-π) *ᵥ y) = (-y 0,reversePlane (event y).2) := by
  refine Prod.ext ?_ ?_
  · change (tiltMatrix (-π) *ᵥ y) 0 = -y 0
    simp [tiltMatrix_zero]
  ext i
  fin_cases i
  · exact tiltMatrix_one (-π) y
  · change (tiltMatrix (-π) *ᵥ y) 2 = -y 2
    simp [tiltMatrix_two]

theorem slabTime_neg (n : ℕ) (t : ℝ) : slabTime n (-t) = slabTime n t :=
  (timeBump n).normed_neg t

theorem slabTime_continuous (n : ℕ) : Continuous (slabTime n) :=
  (timeBump n).continuous_normed

theorem slabTime_compact (n : ℕ) : HasCompactSupport (slabTime n) :=
  (timeBump n).hasCompactSupport_normed

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

/-- Rotating a field reading amounts to pulling the test back. -/
theorem fieldLeg_pull_tilt (hm : RepresentsMoments Q M) {θ : ℝ}
    (h : MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure) {f g : RealTest}
    (hg : ∀ y, g y = f (tiltMatrix (-θ) *ᵥ y)) : pull h (fieldLeg hm f) = fieldLeg hm g := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ h).trans
    ((h.quasiMeasurePreserving.ae_eq_comp (fieldLeg_apply hm f)).trans ?_)
  refine (EventuallyEq.of_eq ?_).trans (fieldLeg_apply hm g).symm
  funext w
  change (tiltField θ w (componentTest 0 f) : ℂ) = (w (componentTest 0 g) : ℂ)
  rw [tiltField_apply]
  apply congrArg Complex.ofReal
  apply congrArg w
  exact SchwartzMap.ext fun y => by rw [tiltTest_apply,componentTest_apply,componentTest_apply,hg]

theorem SlabReading.mirror {ψ : Plane → ℝ} {X : Field 2 → ℝ} (b : SlabReading hm ψ X)
    (h : MeasurePreserving (tiltField π) Q.toMeasure Q.toMeasure) :
    ∃ X' : Field 2 → ℝ, SlabReading hm (ψ ∘ reversePlane) X' ∧
      X' =ᵐ[Q.toMeasure] X ∘ tiltField π := by
  obtain ⟨Y,hY,hx⟩ := b.limit
  have hs := b.smooth.comp reversePlane.contDiff
  have hc := b.compact.comp_homeomorph reversePlane.toHomeomorph
  have hl : Tendsto (fun n => fieldLeg hm (slabTest n hs hc)) atTop (𝓝 (pull h Y.val)) := by
    refine (((pull h).continuous.tendsto _).comp hY).congr fun n => ?_
    refine fieldLeg_pull_tilt hm h fun y => ?_
    change slab n (ψ ∘ reversePlane) (event y) = slab n ψ (event (tiltMatrix (-π) *ᵥ y))
    rw [tiltMatrix_neg_pi,slab,slab]
    dsimp only
    rw [slabTime_neg]
    rfl
  let Z : space Q := ⟨_,mem_planeSpace_of_slab_limit hm hs hc hl⟩
  obtain ⟨X',hm',hx'⟩ := slab_trace_real hm hs hc (Y := Z) hl
  refine ⟨X',⟨hs,hc,hm'.measurable,Z,hl,hx'⟩,?_⟩
  have he := (Lp.coeFn_compMeasurePreserving Y.val h).trans (h.quasiMeasurePreserving.ae_eq_comp hx)
  exact (hx'.symm.trans he).mono fun w hw => Complex.ofReal_injective hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
