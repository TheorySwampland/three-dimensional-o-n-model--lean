module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Vector
import Mathlib.Tactic.Linarith

/-! Scalar limits of integrable insertions on a region, with integrability only required for sufficiently small cutoff radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak

open MeasureTheory Module Finset Filter
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Network.Flow.Joint.Density.Annulus (Total total total_spec)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology Classical


variable {J : Type} [CommRing J] [Algebra ℝ J]
    {f g : ℕ → Vector → J} {x y : J} {s t : Set Vector}

def Approach (s : Set Vector) (f : ℕ → Vector → J) (x : J) : Prop :=
  ∀ μ : Dual ℝ J,
    (∀ᶠ n in atTop, IntegrableOn (fun y => μ (f n y)) s) ∧
      Tendsto (fun n => ∫ z in s, μ (f n z)) atTop (𝓝 (μ x))

namespace Approach

theorem zero : Approach s (fun _ _ => (0 : J)) 0 := by
  intro μ
  simp only [map_zero,integral_zero]
  exact ⟨Eventually.of_forall (fun _ => integrableOn_zero),tendsto_const_nhds⟩

theorem map (h : Approach s f x) (A : J →ₗ[ℝ] J) :
    Approach s (fun n z => A (f n z)) (A x) :=
  fun μ => h (μ.comp A)

theorem left (h : Approach s f x) (a : J) :
    Approach s (fun n z => a * f n z) (a*x) :=
  h.map (LinearMap.mulLeft ℝ a)

theorem right (h : Approach s f x) (a : J) :
    Approach s (fun n z => f n z * a) (x*a) :=
  h.map (LinearMap.mulRight ℝ a)

theorem add (hf : Approach s f x) (hg : Approach s g y) :
    Approach s (fun n z => f n z + g n z) (x+y) := by
  intro μ
  simp only [map_add]
  obtain ⟨h₁,h₂⟩ := hf μ
  obtain ⟨h₃,h₄⟩ := hg μ
  constructor
  · filter_upwards [h₁,h₃] with n hn ht using hn.add ht
  apply (h₂.add h₄).congr'
  filter_upwards [h₁,h₃] with n hn ht using (integral_add hn ht).symm

theorem sub (hf : Approach s f x) (hg : Approach s g y) :
    Approach s (fun n z => f n z - g n z) (x-y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.left (-1))

theorem sum {ι : Type} (a : Finset ι) {F : ι → ℕ → Vector → J} {z : ι → J}
    (h : ∀ i ∈ a, Approach s (F i) (z i)) :
    Approach s (fun n y => ∑ i ∈ a, F i n y) (∑ i ∈ a, z i) := by
  induction a using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (s := s) (J := J))
  | @insert i a hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem unique (hf : Approach s f x) (hg : Approach s f y) : x = y := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro μ
  rw [map_sub,tendsto_nhds_unique (hf μ).2 (hg μ).2,sub_self]

theorem congr (hf : Approach s f x)
    (h : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict s, f n z = g n z) : Approach s g x := by
  intro μ
  constructor
  · filter_upwards [h,(hf μ).1] with n hn ht
    exact ht.congr (hn.mono fun _ hz => congrArg μ hz)
  apply (hf μ).2.congr'
  filter_upwards [h] with n hn
  exact integral_congr_ae (hn.mono fun _ hz => congrArg μ hz)

theorem fixed {u : Vector → J} (h : Total s u x) :
    Approach s (fun _ => u) x := by
  intro μ
  rw [(h μ).2]
  exact ⟨Eventually.of_forall (fun _ => (h μ).1),tendsto_const_nhds⟩

end Approach

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak
end
