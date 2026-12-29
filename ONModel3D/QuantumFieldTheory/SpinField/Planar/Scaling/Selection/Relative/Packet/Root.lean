module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Evolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.RootEquation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.GradientDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Posterior

/-! For the actual center graph, averaging the integrated root
prediction over the finite symmetry group changes no coefficient.
Removing its scalar mean leaves all one-letter conditionals
unchanged. Thus the original stationary channel carries the signed
law at every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Evolution

open Reference Reference.Action Reference.Action.Series Module MvPowerSeries
open Meet Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (Cubic block gradient gradient_unit)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular rootCoordinate rootCoordinate_origin weight_root)
open scoped Classical

variable {A Γ ι : Type} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {U : Cubic Γ K q} {e : Estimates hk} {hh : Homogeneous q}
    {J : U.Sym hk →ₗ[ℝ] (ι → ℝ)} (v : Evolution U e hh J)

def potential := linear (U.I hk) v.W

theorem initial : term 0 v.potential = 0 := by
  rw [potential,term_linear,v.graph.origin,map_zero]

theorem invariant (g : Γ) (d : ι →₀ ℕ) :
    U.onTest hk g (term d v.potential) = term d v.potential := by
  rw [potential,term_linear,U.invariant]

theorem scaled (t : ℝ) (g : Γ) (d : ι →₀ ℕ) :
    U.onTest hk g (term d (Center.scale t v.potential)) =
      term d (Center.scale t v.potential) := by
  simp only [Center.scale,term_linear,LinearMap.smul_apply,LinearMap.id_apply,map_smul,v.invariant]

theorem root_fixed (g : Γ) (d : ι →₀ ℕ) :
    U.onTest hk g (term d (rootCoordinate hh v.T v.potential)) =
      term d (rootCoordinate hh v.T v.potential) := by
  have hp (t : ℝ) (j : ι →₀ ℕ) (f : regular hk) :
      U.onTest hk g (v.T (Center.scale t v.potential) j f) =
        v.T (Center.scale t v.potential) j (U.onTest hk g f) :=
    U.onTest_posterior e (v.posterior _ (Center.scale_zero t v.initial)) (v.scaled t) g j f
  simp only [rootCoordinate,lift_term,Center.average,Center.Quadrature.integrate,term_linear,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,hp,U.onTest_block,v.invariant]

theorem forward :
    change (step v.F) v.potential =
      linear (E := ↥(U.Sym hk)) (U.I hk)
        (linear (F := ↥(U.Sym hk)) (U.C e) (rootCoordinate hh v.T v.potential)) := by
  have hc : change (step v.F) v.potential =
      linear (E := ↥(U.Sym hk)) (U.I hk) (change (step v.F) v.W) := by
    apply Series.ext
    intro d
    simp only [potential,term_linear,change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn,
      map_sum,map_smul]
  have hm : linear ((block hk hh).comp (U.I hk)) v.W =
      linear (block hk hh) v.potential := by
    apply Series.ext
    intro d
    rw [potential,term_linear,term_linear,term_linear,LinearMap.comp_apply]
  rw [hc,← v.graph.equation,Center.Test.motion,hm]
  rfl

theorem root_gradient (i : Site) (d : ι →₀ ℕ) :
    gradient hh e i (term d (change (step v.F) v.potential)) =
      gradient hh e i (term d (rootCoordinate hh v.T v.potential)) := by
  rw [v.forward,term_linear,term_linear,U.project,U.reynolds_fixed hk _ (fun g => v.root_fixed g d),
    map_sub,map_smul,gradient_unit,smul_zero,sub_zero]

theorem orbit (hi : Mixing.Interior K) (he : Insertion.Screen e) :
    Carries K (Center.Test.words e v.Q) v.F := by
  have ha := step_zero v.graph.zero
  have hz : term 0 (change (step v.F) v.potential) = 0 :=
    (change_initial ha _).trans v.initial
  apply v.carries (weight_root e v.potential v.initial hh)
  refine (v.posterior _ v.initial).with_roots hi ha v.center v.right v.left (g0 := hz)
    (fun i => ?_)
  obtain ⟨B,hB,hr⟩ := LocalTest.root_equation he hh v.posterior _ v.initial i
  refine ⟨B,hB,fun x => ?_⟩
  rw [LocalTest.same_gradient e hh hz (rootCoordinate_origin hh v.T v.initial) i
    (v.root_gradient i)]
  exact hr x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Evolution
end
