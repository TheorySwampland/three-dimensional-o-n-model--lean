module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Span

/-!
# Differentiating a tower insertion in an arbitrary separated word

The secant lengths can depend on the generators. Each secant has a
two-point reading that determines its projection. Linearity at nearby
separated centers extends the resulting derivative to the whole span.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {R : Readings P} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {ρ : E → ι} {m : ℕ} {w : Config 2 m}

namespace Readings.Complete

variable (hc : R.Complete) (S : Symmetry P)

theorem projected (i : Fin 3) (x : E) :
    R.Derivative i x (hc.D S i (P.project x)) := by
  intro v hv y
  have he : (fun w => R.pair w x y) = (fun w => R.pair w (P.project x) y) :=
    funext fun _ => (R.pair_project ..).symm
  rw [he]
  exact hc.derivative S i (P.project x) v hv y

theorem secant {i : Fin 3} {x y : E} (hs : Secant.Represents (P.source x) (P.source y) i) :
    hc.D S i (P.project x) = -P.project y := by
  have he := (hc.projected S i x).unique (R.derivative_of_secant hs) S
  rwa [P.project_val, map_neg] at he

theorem word_derivative (hsec : ClosedSecant P)
    (hj : PointSource.Joint ν Y H) (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X) (l : Fin m → ι) (k : Fin m)
    (hw : Function.Injective w) (i : Fin 3) (x : E) :
    fderiv ℝ (H m (Function.update l k (ρ x))) w (Difference.tangent (k,i)) =
      -H m (Function.update l k (ρ (hc.D S i (P.project x)))) w := by
  let F (x : E) := H m (Function.update l k (ρ x))
  let D : E →ₗ[ℝ] E := P.carrier.subtype.comp ((hc.D S i).comp P.project)
  have hlin {v : Config 2 m} (hv : Function.Injective v) :
      IsLinearMap ℝ (fun x => F x v) := Charge.word_linear hj R.growing hρ l k hv
  have hn : ∀ᶠ v in 𝓝 w, Function.Injective v :=
    eventually_mem_set.mpr ((isOpen_injective_config m).mem_nhds hw)
  have hf (x : E) : DifferentiableAt ℝ (F x) w := (hj.analytic _ hw).differentiableAt
  have hL := hlin hw
  change fderiv ℝ (F x) w (Difference.tangent (k,i)) = -F (D x) w
  obtain ⟨κ,g,hg,hs⟩ := hsec
  have hx : x ∈ Submodule.span ℝ (Set.range g) := by rw [hg]; trivial
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hs i j
    have hdiff : Secant.Represents (Y (ρ (g j))) (Y (ρ b)) i :=
      hb.congr (hρ _).symm (hρ _).symm
    have he : F b w = fderiv ℝ (F (g j)) w (Difference.tangent (k,i)) := by
      refine Secant.Represents.acts P.free R.twist R.growing hd hj
        (l := Function.update l k (ρ (g j))) (l' := Function.update l k (ρ b)) (k := k) ?_ ?_ hw
      · simpa only [Function.update_self] using hdiff
      intro a ha
      simp only [Function.update_of_ne ha]
    rw [← he]
    have he' : D (g j) = -(P.project b : E) := congrArg Subtype.val (hc.secant S hb)
    rw [he', hL.map_neg, neg_neg]
    exact Charge.word_project R hj hd hρ l k hw b
  | zero =>
    have he : F 0 =ᶠ[𝓝 w] fun _ => 0 := hn.mono fun _ hv => (hlin hv).map_zero
    rw [map_zero, hL.map_zero, neg_zero, he.fderiv_eq, fderiv_const_apply]
    rfl
  | add a b _ _ ha hb =>
    have he : F (a+b) =ᶠ[𝓝 w] F a + F b := hn.mono fun _ hv => (hlin hv).map_add a b
    rw [he.fderiv_eq, fderiv_add (hf a) (hf b), add_apply, ha, hb, map_add,
      hL.map_add, neg_add]
  | smul c a _ ha =>
    have he : F (c • a) =ᶠ[𝓝 w] c • F a := hn.mono fun _ hv => (hlin hv).map_smul c a
    rw [he.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply, smul_apply, ha, map_smul,
      hL.map_smul, smul_neg]

end Readings.Complete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower
end
