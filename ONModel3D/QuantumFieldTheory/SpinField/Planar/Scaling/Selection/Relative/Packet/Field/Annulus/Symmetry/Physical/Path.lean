module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Even
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-! A common translation preserves the pairing with a lowest state
along a segment in the punctured ball. For each displacement the
exceptional configurations lie in finitely many null cylinders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

theorem avoid (v : Point 2) (n : ℕ) :
    ∀ᵐ x : Config 2 n, ∀ i, ∀ t : ℝ, x i + t • v ≠ 0 := by
  have hs : ℝ ∙ v ≠ ⊤ := by
    by_cases hv : v = 0
    · simp [hv]
    intro he
    have hd := finrank_span_singleton (K := ℝ) hv
    rw [he, finrank_top, show Module.finrank ℝ (Point 2) = 3 by simp [Point]] at hd
    contradiction
  have hp : ∀ᵐ y : Point 2, ∀ t : ℝ, y + t • v ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) (Measure.addHaar_submodule volume _ hs)
    obtain ⟨t, ht⟩ := not_forall.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨-t, by
      rw [neg_smul]
      exact (eq_neg_of_add_eq_zero_left (not_not.mp ht)).symm⟩
  refine ae_all_iff.mpr fun i => ?_
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (Point 2))) i).ae hp

theorem triangle (x y : Point 2) :
    Interaction.radius (x + y) ≤ Interaction.radius x + Interaction.radius y := by
  have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  simp only [Geometry.interaction_radius, he, WithLp.toLp_add]
  exact norm_add_le _ _

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {b : Space G Δ} {n : ℕ}

theorem constant (hc : G.IsConformal (fun _ => Δ)) (hb : Lowest b)
    (l : Fin n → Fin 2) {x : Config 2 n} {v : Point 2} (hi : Function.Injective x)
    (ha : ∀ i, ∀ t : ℝ, x i + t • v ≠ 0)
    (hr : ∀ i, Interaction.radius (x i) + Interaction.radius v < 1) :
    ⟪b,state G Δ l (x + fun _ => v)⟫_ℝ = ⟪b,state G Δ l x⟫_ℝ := by
  let u : Config 2 n := fun _ => v
  let z := fun t : ℝ => x + t • u
  have good (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Good (z t) := by
    refine ⟨fun i j hij => hi (add_right_cancel (show x i + t • v = x j + t • v from hij)),
      fun i => ha i t, fun i => ?_⟩
    refine (triangle (x i) (t • v)).trans_lt (lt_of_le_of_lt ?_ (hr i))
    simp only [Geometry.interaction_radius, Geometry.radius_smul ht.1]
    exact add_le_add_right (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2) _
  let f := fun t : ℝ => ⟪b,state G Δ l (z t)⟫_ℝ
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hz : HasDerivAt z u t := by
      simpa [z] using (((hasDerivAt_id' t).smul_const u).const_add x)
    have hh := (hasDerivAt_const t b).inner ℝ
      ((state_deriv hc l (good t ht)).comp_hasDerivAt t hz)
    rw [inner_zero_left,add_zero,hb.translated l (good t ht) v] at hh
    exact hh
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have he' : f 1 = f 0 := by simpa [sub_eq_zero] using he.symm
  simpa only [f,z,one_smul,zero_smul,add_zero] using he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical
end
