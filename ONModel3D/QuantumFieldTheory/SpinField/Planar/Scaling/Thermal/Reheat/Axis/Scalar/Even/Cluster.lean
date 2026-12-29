module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Descend

/-! A connected estimate in the original magnetic unit before
calibration. Only the cross distances have to grow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Filter QFTInfra.Foundation
open scoped Topology

open Collision
open Collision.Split (bump bump_at)
open FirstZero (table)
open FirstZero.Ball (RealWord word_limit)

variable {S : LatticeFamily} {Q : FieldLaw 2} {C u : ℝ} {n m : ℕ}
    {x : Config 2 n} {y : Config 2 m}

theorem profile_table (hS : IsRawField S) (hQ : Q ∈ family S)
    {x y : Point 2} (hne : x ≠ y) :
    Tendsto (fun k => (table Q [ball x k] [ball y k]).re) atTop
      (𝓝 (profile Q (radius (x-y)))) := by
  have ht := Axis.pair_limit hS hQ x y hne (bump x) (bump y) Rotation.radius
    Rotation.radius_tendsto (bump_at x) (bump_at y)
  dsimp only at ht
  rw [Axis.radial hS hQ hne,Stress.Geometry.interaction_radius,
    ← Axis.component Q (Stress.Geometry.radius_pos (sub_ne_zero.mpr hne))]
    at ht
  obtain ⟨_,_,_,h⟩ := hQ
  refine ht.congr fun k => ?_
  simp only [table,List.map_cons,List.map_nil]
  rw [moment_singleton,magnetic_pair_of_orthogonal (h.orthogonal hS)
    (h.regularLaw hS).products,Complex.ofReal_re]
  rfl

private theorem balls (hS : IsRawField S) (hQ : Q ∈ family S)
    (l : Fin n → Fin 2) (hi : Function.Injective x) :
    Tendsto (fun k => RealWord Q l (fun i => (ball (x i) k).val)) atTop
      (𝓝 (Equator.Magnetic.kernel Q n l x)) := by
  obtain ⟨_,_,hm,hK,_⟩ := Sparse.reconstructs hS hQ
  exact word_limit hm.1 hK l hi Rotation.radius_tendsto fun k i => bump_at (x i) k

private theorem actual_limit (hS : IsRawField S) (hQ : Q ∈ family S)
    (hi : Function.Injective (Fin.append y x)) (l : Fin n → Fin 2) (k : Fin m → Fin 2) :
    Tendsto (fun a => mixed Q (tests x a) (tests y a) l k) atTop
      (𝓝 (covariance (Equator.Magnetic.kernel Q) l k x y)) := by
  obtain ⟨hy,hx,_⟩ := Fin.append_injective_iff.mp hi
  have hu := (balls hS hQ (Fin.append k l) hi).sub
    ((balls hS hQ l hx).mul (balls hS hQ k hy))
  refine hu.congr fun a => ?_
  have ht : (fun i => (ball (Fin.append y x i) a).val) =
      Fin.append (fun i => (tests y a i).val) (fun i => (tests x a i).val) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left,Fin.append_right,tests]
  rw [ht]
  rfl

private theorem far_tests (hS : IsRawField S) (hQ : Q ∈ family S)
    (hi : Function.Injective (Fin.append y x))
    (h₁ : ∀ i j, i ≠ j → profile Q (radius (x i-x j)) < C)
    (h₂ : ∀ i j, i ≠ j → profile Q (radius (y i-y j)) < C)
    (h₃ : ∀ i j, profile Q (radius (x i-y j)) < C*u) :
    ∀ᶠ a in atTop, Far Q (tests x a) (tests y a) C u := by
  obtain ⟨hy,hx,hd⟩ := Fin.append_injective_iff.mp hi
  have aux {d : ℕ} {z : Config 2 d} (hz : Function.Injective z)
      (h : ∀ i j, i ≠ j → profile Q (radius (z i-z j)) < C) :
      ∀ᶠ a in atTop, ∀ i j, i ≠ j → (table Q [tests z a i] [tests z a j]).re ≤ C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    exact ((profile_table hS hQ (hz.ne hij)).eventually_le_const
      (h i j hij)).mono fun _ h _ => h
  have hf : ∀ᶠ a in atTop, ∀ i j, (table Q [tests x a i] [tests y a j]).re ≤ C*u :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (profile_table hS hQ (hd j i).symm).eventually_le_const (h₃ i j)
  have hb : ∀ᶠ a in atTop, ∀ i j, (table Q [tests y a i] [tests x a j]).re ≤ C*u :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (profile_table hS hQ (hd i j)).eventually_le_const (by
        rw [← Stress.Geometry.radius_neg,neg_sub]
        exact h₃ j i)
  filter_upwards [aux hx h₁,aux hy h₂,hf,hb] with a h₁ h₂ hf hb
  exact ⟨h₁,h₂,hf,hb⟩

theorem connected_bound (hS : IsRawField S) (hQ : Q ∈ family S) (l : Fin n → Fin 2)
    (k : Fin m → Fin 2) (hn : _root_.Even n) (hc : 0 ≤ C) :
    ∃ B ≥ (0:ℝ), ∀ (x : Config 2 n) (y : Config 2 m), Function.Injective (Fin.append y x) →
      (∀ i j, i ≠ j → profile Q (radius (x i-x j)) < C) →
      (∀ i j, i ≠ j → profile Q (radius (y i-y j)) < C) →
      ∀ u : ℝ, 0 < u → u ≤ 1 → (∀ i j, profile Q (radius (x i-y j)) < C*u) →
      |covariance (Equator.Magnetic.kernel Q) l k x y| ≤ B*u^2 := by
  obtain ⟨B,hB,hh⟩ := mixed_far (source hS hQ) l k hc hn
  refine ⟨B,hB,fun x y hi ha hb u hu hu' hd => ?_⟩
  exact le_of_tendsto (actual_limit hS hQ hi l k).abs
    ((far_tests hS hQ hi ha hb hd).mono fun _ h => hh _ _ _ hu hu' h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end
