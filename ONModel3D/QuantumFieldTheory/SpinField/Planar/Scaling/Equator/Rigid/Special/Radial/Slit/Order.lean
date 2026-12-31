module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Slit.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Advance.Markov
import Mathlib.Tactic.FinCases

/-! Reading a stress insertion on either side of the slit.
The heat distances are integer layer counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (reindex lower upper)
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Planar.Recovery.Plane.Sheet.Mirror.Time (Bounded observe)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open Selection.Network.Eliminate.Origin.Outside (turn turn_shift turn_apply turn_embedding V)
open Thermal.Exclusion
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Opposite (reverse)
open Thermal.Exclusion.Detection.Mixing.Purify (recenter)
open Axis.Purity.Insert (sandwich sandwich_observe sandwich_adjoint flip_bounded lift)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {X Y F Z : Observable} (hX : IsBoundedObservable X) {p a b q r : ℕ}

private theorem combine (hY : IsBoundedObservable Y) (hF : IsBoundedObservable F)
    (hd : DependsOn X (lower 2 (p:ℤ)))
    (hf : DependsOn F {u : Site | |u 0| ≤ (r:ℤ)}) (ha : r ≤ a) (hb : r ≤ b)
    (he : read q Y = fun σ => (F (shift (lift a) σ) : ℂ) * read p X (shift (lift (a+b)) σ)) :
    V ν q Y hY = sandwich hν hF a b (V ν p X hX) := by
  rw [observe_eq,observe_eq]
  have hm := measured hY q
  have hk := bounded hY q
  rw [he] at hm hk
  exact (Planar.Recovery.Plane.Sheet.Mirror.Time.observe_congr he _ hm _ hk).trans
    (sandwich_observe hν hF a b hf ha hb (future hX p hd) (bounded hX p) hm hk).symm

theorem before (hZ : IsBoundedObservable Z) (hF : IsBoundedObservable F)
    (hd : DependsOn X (lower 2 (p:ℤ))) (he : F = Z ∘ reindex (turn (p+b)))
    (hf : DependsOn F {u : Site | |u 0| ≤ (r:ℤ)}) (ha : r ≤ a) (hb : r ≤ b)
    (hq : q = p+b+a) :
    V ν q (X*Z) (hX.mul hZ) = sandwich hν hF a b (V ν p X hX) := by
  refine combine hν hX _ _ hd hf ha hb ?_
  funext σ
  change ((X (reindex (turn q) σ) * Z (reindex (turn q) σ) : ℝ) : ℂ) = _
  have hx : X (reindex (turn q) σ) = X (reindex (turn p) (shift (lift (a+b)) σ)) := by
    rw [show q = p+(a+b) by omega]
    exact congrFun (turn_shift p (a+b) X) σ
  have hz : Z (reindex (turn q) σ) = F (shift (lift a) σ) := by
    rw [he,hq]
    exact congrFun (turn_shift (p+b) a Z) σ
  rw [hx,hz,Complex.ofReal_mul,mul_comm]
  rfl

theorem one_bounded : IsBoundedObservable (1 : Observable) :=
  ⟨measurable_const,1,fun _ => abs_one.le⟩

theorem after (Z : Wall.Observable) (hF : IsBoundedObservable F)
    (he : F = ⇑Z ∘ reindex (turn (p+b)))
    (hf : DependsOn F {u : Site | |u 0| ≤ (r:ℤ)}) (ha : r ≤ a) (hb : r ≤ b) :
    V ν 0 (reverse (recenter p Z)) (.of_continuous (reverse (recenter p Z)).continuous) =
      (sandwich hν hF a b).adjoint (V ν 0 1 one_bounded) := by
  have hflip : DependsOn (Axis.Purity.Insert.flip F) {u : Site | |u 0| ≤ (r:ℤ)} := by
    intro σ τ h
    apply hf
    intro z hz
    apply h
    change |QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 z 0| ≤ (r:ℤ)
    simpa [QFTInfra.Lattice.MaximalCorrelation.axisReflection] using (show |z 0| ≤ (r:ℤ) from hz)
  rw [sandwich_adjoint]
  refine combine hν one_bounded _ _ (fun _ _ _ => rfl) hflip hb ha ?_
  funext σ
  change ((reverse (recenter p Z) (reindex (turn 0) σ) : ℝ) : ℂ) =
    (Axis.Purity.Insert.flip F (shift (lift b) σ) : ℂ) * ((1:ℝ) : ℂ)
  rw [Complex.ofReal_one,mul_one,he]
  refine congrArg Complex.ofReal (congrArg Z (funext fun z => congrArg σ ?_))
  change turn 0 (Stiffness.Markov.mirror 2 0 ((Positive.Transfer.move p).symm z)) =
    lift b + QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0 (turn (p+b) z)
  funext j
  fin_cases j <;> simp [lift,turn_apply,Stiffness.Markov.mirror,
    QFTInfra.Lattice.MaximalCorrelation.axisReflection,QFTInfra.LatticeMaximalCorrelation.axisReflection,
    Positive.Transfer.move]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen
end
