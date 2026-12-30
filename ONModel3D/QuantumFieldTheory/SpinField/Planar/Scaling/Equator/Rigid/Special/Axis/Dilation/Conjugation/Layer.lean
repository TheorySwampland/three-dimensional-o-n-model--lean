module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation.Section
import Mathlib.Tactic.Linarith

/-! Complex conjugation of the lattice coordinates. The vacuum amplitude and
all indicator vectors are real, and the class of operators supported on a
finite patch is closed under conjugation of the matrix entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality

open Equator.Loop.Time.Light Equator.Loop.Time.Light.Plane
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Matrix Filter MeasureTheory StatisticalMechanics
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open scoped ComplexConjugate InnerProductSpace

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {J : Conjugation H} {J' : Conjugation K} {J'' : Conjugation L}

/-- An operator that is real for two conjugations. -/
def Real (J : Conjugation H) (J' : Conjugation K) (A : H →L[ℂ] K) : Prop :=
  ∀ x, J'.act (A x) = A (J.act x)

theorem Real.comp {A : H →L[ℂ] K} {B : K →L[ℂ] L} (hB : Real J' J'' B) (hA : Real J J' A) :
    Real J J'' (B.comp A) := fun x => by
  rw [ContinuousLinearMap.comp_apply, hB, hA, ContinuousLinearMap.comp_apply]

theorem Real.adjoint [CompleteSpace H] [CompleteSpace K] {A : H →L[ℂ] K} (hA : Real J J' A) :
    Real J' J A.adjoint := fun x => by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, ← J'.twice (A y), J'.inner_eq, hA,
    ← ContinuousLinearMap.adjoint_inner_right, ← J.twice y, J.inner_eq, J.twice]

/-- Conjugation of the coordinates. -/
def coords (n : Type*) [Fintype n] : Conjugation (EuclideanSpace ℂ n) where
  act := {
    toFun x := WithLp.toLp 2 fun i => conj (x i)
    invFun x := WithLp.toLp 2 fun i => conj (x i)
    left_inv x := by ext i; simp
    right_inv x := by ext i; simp
    map_add' x y := by ext i; simp
    map_smul' z x := by ext i; simp
    norm_map' x := by simp [EuclideanSpace.norm_eq] }
  twice x := by
    ext i
    change conj (conj (x i)) = x i
    rw [starRingEnd_self_apply]
  inner_eq x y := by
    simp only [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪conj (x i), conj (y i)⟫_ℂ = ⟪y i, x i⟫_ℂ
    simp only [RCLike.inner_apply, starRingEnd_self_apply]
    ring

theorem coords_apply {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) (i : n) :
    (coords n).act x i = conj (x i) := rfl

theorem direction_real {x : H} (hx : J.act x = x) :
    J.act (Plane.direction x) = Plane.direction x := by
  rw [Plane.direction, map_smulₛₗ, map_inv₀, Complex.conj_ofReal, hx]

theorem frame_real {I : Type*} [Fintype I] {u : I → H} (hu : ∀ i, J.act (u i) = u i) :
    Real (coords I) J (Plane.frame u) := fun x => by
  rw [Plane.frame_apply, Plane.frame_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, direction_real (hu i), coords_apply]

theorem align_real [CompleteSpace H] {I : Type*} [Fintype I] {u : I → H} {v : I → K}
    (hu : ∀ i, J.act (u i) = u i) (hv : ∀ i, J'.act (v i) = v i) :
    Real J J' (Plane.align u v) := (frame_real hv).comp (frame_real hu).adjoint

/-- Conjugation of a matrix conjugates its entries. -/
theorem push_matrix {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (coords n).push (toEuclideanCLM (𝕜 := ℂ) (n := n) M) =
      toEuclideanCLM (𝕜 := ℂ) (n := n) (M.map conj) := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  rw [Conjugation.push_apply, coords_apply]
  change conj ((M *ᵥ fun j => conj (x j)) i) = ((M.map conj) *ᵥ fun j => x j) i
  simp only [mulVec, dotProduct, map_sum, map_mul, starRingEnd_self_apply, Matrix.map_apply]

/-- The coordinate conjugation of a lattice layer. -/
def layer (p : Index) : Conjugation (Wave.Layer p) := coords _

theorem push_region {α : Type*} [DecidableEq α] {s u : Finset α} (hs : s ⊆ u)
    (M : Matrix (UniqueCFT.Entropy.Pattern s) (UniqueCFT.Entropy.Pattern s) ℂ) :
    (coords _).push (Wave.onRegion hs M) = Wave.onRegion hs (M.map conj) := by
  rw [Wave.onRegion, push_matrix, Wave.onRegion]
  congr 1
  ext p q
  simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.one_apply]
  split <;> simp

theorem push_on {V : Ultrafilter Index} {P : Patch} {X : Ultra.operators Wave.Layer}
    (hX : Wave.On V P X) : Wave.On V P (push layer X) := by
  filter_upwards [hX] with p hp
  obtain ⟨hs,M,hM⟩ := hp
  refine ⟨hs, M.map conj, ?_⟩
  change (layer p).push (X.val p) = _
  rw [hM]
  exact push_region hs M

theorem state_real (p : Index) : (layer p).act (Wave.state.val p) = Wave.state.val p := by
  ext z
  change conj (Wave.state.val p z) = Wave.state.val p z
  change conj ((_ : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal]
  rfl

theorem sample_real (p : Index) {s : Finset Bit} (x : Row s) :
    (layer p).act (sampleAtom p x) = sampleAtom p x := by
  by_cases hs : s ⊆ Patch.total p
  · ext z
    change conj ((sampleAtom p x).ofLp z) = (sampleAtom p x).ofLp z
    have hz : conj (Wave.state.val p z) = Wave.state.val p z := congrArg (fun v => v z) (state_real p)
    simp only [sampleAtom, dite_eq_left hs]
    split
    · exact hz
    · exact map_zero _
  · rw [sampleAtom, dite_eq_right hs, map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality
end
