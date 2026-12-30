module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Color
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Free
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import Mathlib.Tactic.Linarith

/-! The cube group and the signed permutations of the two colors act on
the lattice spins. They keep the free state, the free cubes and all
averages from a wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open OrderedPhase.Wall (signedPermutation_mapsBonds signedPermutation_stable)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Recovery.Letter (Tag.Color)
open Recovery.Letter.Restart.Symmetry (Group3 Space Signed site site_box site_add)

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

/-- The signed permutation of the two colors. -/
def color (s : Recovery.Letter.Restart.Symmetry.Spin) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  Stress.Color.action s.perm fun i => !s.flip i

theorem color_apply (s : Recovery.Letter.Restart.Symmetry.Spin) (x : SpinSpace 2)
    (j : Fin (2:ℕ+)) : color s x (s.perm j) = s.sign j*x j := by
  have hs : Stress.Color.coeff (fun i => !s.flip i) j = s.sign j := by
    cases h : s.flip j <;> simp [Stress.Color.coeff,Signed.sign,h,Stress.direction]
  have h : color s (EuclideanSpace.single j (1:ℝ)) = s.sign j • EuclideanSpace.single (s.perm j) (1:ℝ) :=
    (Stress.Color.action_single s.perm (fun i => !s.flip i) j).trans
      (congrArg (· • EuclideanSpace.single (s.perm j) (1:ℝ)) hs)
  have h₁ : inner ℝ (color s (EuclideanSpace.single j (1:ℝ))) (color s x) = x j :=
    (LinearIsometryEquiv.inner_map_map _ _ _).trans
      ((EuclideanSpace.inner_single_left j (1:ℝ) x).trans (by simp))
  have h₂ : inner ℝ (color s (EuclideanSpace.single j (1:ℝ))) (color s x) = s.sign j*color s x (s.perm j) :=
    (congrArg (fun v => inner ℝ v (color s x)) h).trans ((real_inner_smul_left _ _ _).trans
      (congrArg (s.sign j*·) ((EuclideanSpace.inner_single_left (s.perm j) (1:ℝ) (color s x)).trans
        (by simp))))
  have h₃ : s.sign j*s.sign j = 1 := (sq _).symm.trans (s.sign_sq j)
  exact ((congrArg (s.sign j*·) (h₁.symm.trans h₂)).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (·*color s x (s.perm j)) h₃).trans (one_mul _)))).symm

theorem color_mul (s t : Recovery.Letter.Restart.Symmetry.Spin) (x : SpinSpace 2) :
    color (s*t) x = color s (color t x) := by
  refine PiLp.ext fun i => ?_
  obtain ⟨j,rfl⟩ := (s*t).perm.surjective i
  have hs : (s*t).sign j = s.sign (t.perm j)*t.sign j := by
    change (if t.flip j ^^ s.flip (t.perm j) then (-1:ℝ) else 1) = _
    cases ht : t.flip j <;> cases hv : s.flip (t.perm j) <;> simp [Signed.sign,ht,hv]
  rw [color_apply (s*t) x j]
  change _ = color s (color t x) (s.perm (t.perm j))
  rw [color_apply s (color t x) (t.perm j),color_apply t x j,hs,mul_assoc]

/-- The site map of the cube group is a signed permutation of the axes. -/
theorem site_signed (u : Space) : ⇑(site u) =
    signedPermutation (u⁻¹).perm (fun i => if (u⁻¹).flip i then -1 else 1) := by
  funext x i
  change (if (u⁻¹).flip i then -(x ((u⁻¹).perm i)) else x ((u⁻¹).perm i)) =
    (if (u⁻¹).flip i then -1 else 1)*x ((u⁻¹).perm i)
  split_ifs <;> ring

private theorem unit (u : Space) (i : Fin 3) :
    (if (u⁻¹).flip i then -1 else 1 : ℤ) = 1 ∨ (if (u⁻¹).flip i then -1 else 1 : ℤ) = -1 := by
  split_ifs <;> simp

/-- The action on the spins. -/
def turn (a : Group3) (σ : Ω) : Ω := rotateConfig (color a.2) (σ ∘ site a.1⁻¹)

theorem turn_mul (a b : Group3) (σ : Ω) : turn a (turn b σ) = turn (a*b) σ := by
  funext x
  refine Subtype.ext ?_
  change color a.2 (color b.2 (σ (site b.1⁻¹ (site a.1⁻¹ x))).val) = color (a.2*b.2) (σ (site (a.1*b.1)⁻¹ x)).val
  rw [color_mul,mul_inv_rev,map_mul]
  rfl

theorem turn_one (σ : Ω) : turn 1 σ = σ := by
  have h (x : SpinSpace 2) : color 1 x = x := by
    refine PiLp.ext fun j => ?_
    refine (color_apply 1 x j).trans ?_
    change (if false then (-1:ℝ) else 1)*x j = x j
    simp
  funext x
  refine Subtype.ext ?_
  change color 1 (σ (site (1:Space)⁻¹ x)).val = (σ x).val
  rw [h,inv_one,map_one]
  rfl

theorem turn_continuous (a : Group3) : Continuous (turn a) :=
  (rotateConfig (color a.2)).continuous.comp (continuous_pi fun x => continuous_apply (site a.1⁻¹ x))

theorem turn_law {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) (a : Group3) :
    MeasurePreserving (turn a) ν.toMeasure ν.toMeasure := by
  have h₁ : MeasurePreserving (fun σ : Ω => σ ∘ site a.1⁻¹) ν.toMeasure ν.toMeasure := by
    rw [site_signed]
    exact (NonGaussian.Threshold.reflected hν).1.cubic _ _ (unit a.1⁻¹)
  exact (⟨(rotateConfig (color a.2)).measurable,congrArg ProbabilityMeasure.toMeasure
    (rotate_free (color a.2) hν)⟩ : MeasurePreserving (rotateConfig (color a.2)) ν.toMeasure ν.toMeasure).comp h₁

theorem turn_cube (a : Group3) (n : ℕ) {X : Ω → ℝ} (hX : DependsOn X (box n : Set Site)) :
    DependsOn (fun σ => X (turn a σ)) (box n : Set Site) := by
  intro σ τ e
  refine hX fun x hx => ?_
  exact congrArg (rotatePoint (color a.2)) (e _ ((site_box a.1⁻¹ n x).mp hx))

theorem turn_free (a : Group3) (n : ℕ) {X : Ω → ℝ} (hX : Measurable X)
    (hs : DependsOn X (box n : Set Site)) :
    ∫ σ, X (turn a σ) ∂(freeCube n).toMeasure = ∫ σ, X σ ∂(freeCube n).toMeasure := by
  have h₁ : MeasurePreserving (fun σ : Ω => σ ∘ site a.1⁻¹) (freeCube n).toMeasure
      (freeCube n).toMeasure := by
    rw [site_signed]
    exact freeCube_cubic n _ _ (unit a.1⁻¹)
  rw [← integral_freeCube_rotate hX hs (color a.2)]
  have hY : Measurable fun σ : Ω => X (rotateConfig (color a.2) σ) :=
    hX.comp (rotateConfig (color a.2)).measurable
  conv_rhs => rw [← h₁.map_eq]
  exact (integral_map h₁.measurable.aemeasurable hY.aestronglyMeasurable).symm

private theorem reindex_law (u : Space) (n : ℕ) (σ : Ω) :
    ((updateLaw betaChi (box n) σ).toMeasure).map (fun τ => τ ∘ site u) =
      (updateLaw betaChi (box n) (σ ∘ site u)).toMeasure := by
  have hc : Continuous fun τ : Ω => τ ∘ site u := continuous_pi fun x => continuous_apply (site u x)
  have hp : IsProbabilityMeasure (((updateLaw betaChi (box n) σ).toMeasure).map
      (fun τ => τ ∘ site u)) := (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map hc.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  let G : C(Ω,ℝ) := ⟨fun τ => F (τ ∘ site u),F.continuous.comp hc⟩
  refine (integral_updateLaw betaChi (box n) σ G).trans
    (Eq.trans ?_ (integral_updateLaw betaChi (box n) (σ ∘ site u) F.toContinuousMap).symm)
  have he := site_signed u
  exact update_expectation_comp (he ▸ signedPermutation_mapsBonds _ _ (unit u))
    (site u).bijective (he ▸ signedPermutation_stable _ _ (unit u) n) (fun τ => F τ) σ

theorem turn_average (a : Group3) (n : ℕ) {X : Ω → ℝ} (hX : Measurable X) (σ : Ω) :
    gibbsAverage (box n) (fun τ => X (turn a τ)) σ = gibbsAverage (box n) X (turn a σ) := by
  have hc : Continuous fun τ : Ω => τ ∘ site a.1⁻¹ :=
    continuous_pi fun x => continuous_apply (site a.1⁻¹ x)
  have hY : Measurable fun σ : Ω => X (rotateConfig (color a.2) σ) :=
    hX.comp (rotateConfig (color a.2)).measurable
  have h₁ : (updateLaw betaChi (box n) (turn a σ)).toMeasure =
      ((updateLaw betaChi (box n) (σ ∘ site a.1⁻¹)).toMeasure).map (rotateConfig (color a.2)) :=
    congrArg ProbabilityMeasure.toMeasure
      (rotate_updateLaw (color a.2) betaChi (box n) (σ ∘ site a.1⁻¹)).symm
  unfold gibbsAverage
  rw [h₁,integral_map (rotateConfig (color a.2)).measurable.aemeasurable hX.aestronglyMeasurable,
    ← reindex_law,integral_map hc.measurable.aemeasurable hY.aestronglyMeasurable]
  rfl

theorem turn_shift (a : Group3) (e : Site) (σ : Ω) :
    θ e (turn a σ) = turn a (θ (site a.1⁻¹ e) σ) := by
  funext x
  change rotatePoint (color a.2) (σ (site a.1⁻¹ (e+x))) = rotatePoint (color a.2) (σ (site a.1⁻¹ e+site a.1⁻¹ x))
  rw [site_add]

/-- Every signed permutation of the colors is one of these motions. -/
theorem turn_color (g : Tag.Color) {U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2} (hU : g.Acts U) :
    ∃ a : Group3, ∀ σ, turn a σ = rotateConfig U σ := by
  let s : Recovery.Letter.Restart.Symmetry.Spin := ⟨g.perm.symm,fun j => g.negative (g.perm.symm j)⟩
  have h (x : SpinSpace 2) : color s x = U x := by
    refine PiLp.ext fun i => ?_
    rw [hU x i]
    have h₁ := color_apply s x (g.perm i)
    have h₂ : s.perm (g.perm i) = i := g.perm.symm_apply_apply i
    have h₃ : s.sign (g.perm i) = if g.negative i then -1 else 1 := by
      exact congrArg (fun j => if g.negative j then (-1:ℝ) else 1) (g.perm.symm_apply_apply i)
    rw [h₂,h₃] at h₁
    refine h₁.trans ?_
    unfold Tag.Color.value
    split_ifs <;> ring
  refine ⟨(1,s),fun σ => ?_⟩
  funext x
  refine Subtype.ext ?_
  change color s (σ (site (1:Space)⁻¹ x)).val = U (σ x).val
  rw [h,inv_one,map_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
