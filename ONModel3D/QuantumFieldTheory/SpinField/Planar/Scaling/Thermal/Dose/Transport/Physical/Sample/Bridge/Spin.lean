module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Candidate

/-! Reconstruct the spin action on the radial space from magnetic color
covariance. On the span of smeared probes, invariance of the measured
coefficients suffices for membership in the neutral sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge

open Submodule Set
open scoped InnerProductSpace

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open NonGaussian (betaChi)
open Stress Stress.Insertion.Radial
open Stress.Multiple.Expansion.Window (Valid)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Uniqueness.Rank.Radial

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

local notation "K₀" => magneticExtension (normalizedKernel Q)
local notation "δ" => dimension p Q

def Rotates (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (U : Spin.Frame)
    (R : Space G Δ →ₗᵢ[ℝ] Space G Δ) : Prop :=
  ∀ a : Word, R (vector G Δ a) = ∑ i, Spin.coefficient U a.label i • vector G Δ (Spin.recolor a i)

private theorem construct {U : Spin.Frame}
    (hc : ∀ (a b : Word) (i : Spin.Color a.length) (j : Spin.Color b.length),
      ⟪vector G Δ (Spin.recolor a i),vector G Δ (Spin.recolor b j)⟫_ℝ =
        ∑ k, ∑ l, Spin.coefficient U i k * Spin.coefficient U j l *
          ⟪vector G Δ (Spin.recolor a k),vector G Δ (Spin.recolor b l)⟫_ℝ) :
    ∃ R, Rotates G Δ U R := by
  let v (a : Word) : Space G Δ := ∑ i, Spin.coefficient U a.label i • vector G Δ (Spin.recolor a i)
  refine Thermal.Exclusion.Detection.Positive.Disk.transport (vector G Δ) v ?_ ?_
  · intro x hx
    apply inner_vector_ext
    intro a
    rw [inner_zero_left,hx]
  intro a b
  simp only [v,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (hc a b a.label b.label).symm
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (· * _) (mul_comm _ _)

theorem color_action (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (U : Spin.Frame) :
    ∃ R, Rotates K₀ δ U R := by
  choose σ d hd using fun y : ↥(clusterLaws ν S p) =>
    Thermal.Dose.Recovery.spectral hν hS hp hw y.property
  let y : ↥(clusterLaws ν S p) := ⟨Q,hQ⟩
  have h (a b : Word) := Spin.atom_covariant (Δ := fun z => dimension p z.val)
    d hν hS hp y a b U
  have hy : (d y).K = normalizedKernel Q := (hd y).1
  rw [← hy]
  exact construct (U := U) h

theorem Rotates.state_eq {U : Spin.Frame} {R : Space G Δ →ₗᵢ[ℝ] Space G Δ} (h : Rotates G Δ U R)
    {m : ℕ} (i : Spin.Color m) {x : Config 2 m} (hx : Good x) :
    R (state G Δ i x) = ∑ j, Spin.coefficient U i j • state G Δ j x := by
  have he := h (hx.word i)
  simp only [vector_eq_state] at he
  exact he

theorem Rotates.window_eq {U : Spin.Frame} {R : Space G Δ →ₗᵢ[ℝ] Space G Δ} (h : Rotates G Δ U R)
    (hc : G.IsConformal (fun _ => Δ)) {m : ℕ} (i : Spin.Color m) {f : Fin m → RealTest} (hf : Valid f) :
    R (Stress.Multiple.Expansion.Window.window G Δ i f) = ∑ j, Spin.coefficient U i j • Stress.Multiple.Expansion.Window.window G Δ j f := by
  let T := R.toContinuousLinearMap
  change T (Stress.Multiple.Expansion.Window.window G Δ i f) = _
  have hi (j : Spin.Color m) := Stress.Multiple.Expansion.Window.integrable hc j hf
  have hs (j : Spin.Color m) : Integrable (fun x : Config 2 m =>
      Spin.coefficient U i j • (∏ k, f k (x k)) • state G Δ j x) :=
    (hi j).smul (Spin.coefficient U i j)
  simp only [Stress.Multiple.Expansion.Window.window,← integral_smul]
  rw [← T.integral_comp_comm (hi i),← integral_finsetSum _ (fun j _ => hs j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [map_smul]
  by_cases hz : (∏ k, f k (x k)) = 0
  · simp [hz]
  have hx := hf.good (x := x) fun k => subset_tsupport _ (Function.mem_support.mpr
    (Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ _)))
  rw [show T (state G Δ i x) = _ from h.state_eq i hx,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm ..

private theorem fixed_on_span {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : I → E} (R : E →ₗᵢ[ℝ] E) {x : E} (hx : x ∈ spanOf v)
    (he : ∀ i, ⟪x,R (v i)⟫_ℝ = ⟪x,v i⟫_ℝ) :
    R x = x := by
  have he' : Set.EqOn (fun y => ⟪x,R y⟫_ℝ) (fun y => ⟪x,y⟫_ℝ) (range v) := by
    rintro _ ⟨i,rfl⟩
    exact he i
  have hi : ⟪x,R x⟫_ℝ = ⟪x,x⟫_ℝ :=
    ContinuousLinearMap.eqOn_closure_span
      (f := (innerSL ℝ x).comp R.toContinuousLinearMap) (g := innerSL ℝ x) he' hx
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,R.inner_map_map,
    real_inner_comm x (R x),hi,sub_self]

def readings {I : Type*} {m : I → ℕ} (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (f : ∀ i, Fin (m i) → RealTest) (v : Σ i, Spin.Color (m i)) : Space G Δ :=
  Stress.Multiple.Expansion.Window.window G Δ v.2 (f v.1)

theorem neutral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hr : Uniqueness.Realizes ν S p u Q)
    {I : Type*} {m : I → ℕ} {f : ∀ i, Fin (m i) → RealTest} (hf : ∀ i, Valid (f i))
    {x : Space K₀ δ} (hx : x ∈ spanOf (readings K₀ δ f))
    (hi : ∀ i, Spin.Invariant (fun j => ⟪x,Stress.Multiple.Expansion.Window.window K₀ δ j (f i)⟫_ℝ)) :
    x ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) δ := by
  have hc := (Thermal.Dose.Sphere.Scale.measured hν hS hp hw hr.cluster).1.conformal
  refine Wall.Read.Symmetry.neutral_of_spin hν hS hp hw hr ?_
  intro a U i
  obtain ⟨R,hR⟩ := color_action hν hS hp hw hr.cluster U
  have hfix : R x = x := by
    refine fixed_on_span R hx ?_
    rintro ⟨b,j⟩
    change ⟪x,R (Stress.Multiple.Expansion.Window.window K₀ δ j (f b))⟫_ℝ = ⟪x,Stress.Multiple.Expansion.Window.window K₀ δ j (f b)⟫_ℝ
    rw [hR.window_eq hc j (hf b),inner_sum]
    simp only [real_inner_smul_right]
    exact (hi b U j).symm
  dsimp only
  rw [← R.inner_map_map x (vector K₀ δ (Spin.recolor a i)),hfix,hR (Spin.recolor a i),inner_sum]
  simp only [real_inner_smul_right]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Bridge
end
