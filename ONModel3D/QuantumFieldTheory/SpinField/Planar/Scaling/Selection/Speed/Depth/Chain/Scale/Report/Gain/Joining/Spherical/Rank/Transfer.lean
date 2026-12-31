module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Rank.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Definition

/-! The same projected labels remain quantitatively onto as soon as the projected label pairings converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Rank

open Filter Network.Flow
open Network.Flow.Cut (Combination probe synth synth_apply weighted)
open scoped Topology Classical


variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {m : ℕ} {M p d D : ℝ}


def Limit (l : Filter I) (U : Submodule ℝ (Hall K Δ)) [FiniteDimensional ℝ U]
    (A : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)) : Prop :=
  ∀ x : Combination, Strong l (fun i => A i (labels (k i) (δ i) x))
    (U.starProjection (labels K Δ x))

variable {A : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i)}
    {U : Submodule ℝ (Hall K Δ)} [FiniteDimensional ℝ U]

theorem transfer (u : Motion l P k δ Q K Δ) (hA : Limit l U A)
    {x : Fin m → Combination} (hx : Normal U x) :
    ∃ M ≥ (1:ℝ), ∀ᶠ i in l, ∀ V : Submodule ℝ (Hall (k i) (δ i)),
      ∀ [FiniteDimensional ℝ V], A i = V.starProjection → Reach V x M := by
  let z := labels K Δ ∘ x
  let v := fun i => labels (k i) (δ i) ∘ x
  have hv (j) : Tendsto (fun i => ⟪v i j,v i j⟫) l (𝓝 ⟪z j,z j⟫) := u.pair _ _
  obtain ⟨L,_,hL⟩ := Low.probe_norm (f := v) (z := z) hv
  obtain ⟨C,_,hC⟩ := Cut.weighted_uniform (p := v) (z := z) hv (fun _ => 1)
  let T (i) := ((probe (v i)).comp (A i)).comp (synth (v i))
  have ht : Tendsto T l (𝓝 1) := by
    rw [← show ((probe z).comp U.starProjection).comp (synth z) = 1 from hx]
    apply Cut.tendsto_matrix
    intro a b
    simp only [T,Cut.step_entry]
    exact (u.label (x a)).test (hA (x b)).weak
  have hn := (tendsto_const_nhds (x := (1 : (Fin m → ℝ) →L[ℝ] Fin m → ℝ))).sub ht
  rw [sub_self] at hn
  have hh := hn.norm
  rw [norm_zero] at hh
  refine ⟨max 1 (max L (2*C)),le_max_left _ _,?_⟩
  filter_upwards [hL,hC,hh.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with i hi hj he V hV h
  have hw : weighted (v i) (fun _ => 1) = synth (v i) := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [Cut.weighted_apply,synth_apply,one_mul]
  rw [hw] at hj
  change ‖1 - ((probe (v i)).comp (A i)).comp (synth (v i))‖ ≤ 1/2 at he
  rw [h] at he
  exact reach hi hj ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) he

theorem Normal.reach {x : Fin m → Combination} (hx : Normal U x) :
    ∃ M ≥ (1:ℝ), Reach U x M := by
  let z := labels K Δ ∘ x
  refine ⟨max 1 (max ‖probe z‖ (2*‖synth z‖)),le_max_left _ _,Rank.reach le_rfl le_rfl
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) ?_⟩
  unfold Normal at hx
  rw [hx,sub_self,norm_zero]
  norm_num

end Rank

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
