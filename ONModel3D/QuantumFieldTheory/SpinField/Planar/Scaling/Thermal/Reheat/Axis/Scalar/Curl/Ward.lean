module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Closed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Weak
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Testing the physical tensor against second derivatives gives the
weak curl equation for its column divergences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress.Insertion.Radial
open scoped Topology ContDiff

private theorem isOpen_separated {n : ℕ} (y : Config 2 n) :
    IsOpen {x : Point 2 | Function.Injective (Fin.cons x y)} :=
  (Stress.Fixed.Construction.isOpen_injective_config (n + 1)).preimage
    (continuous_id.finCons (A := fun _ : Fin (n + 1) => Point 2) continuous_const)

def Orthogonal (F : Entries) : Prop :=
  ∀ (a : Word) (g : Point 2 → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
    tsupport g ⊆ {x : Point 2 | Function.Injective (Fin.cons x a.outer)} → ∀ i j : Fin 3,
    (∫ x : Point 2, ∑ k : Fin 3,
      (F a.length a.label a.outer k j x *
          fderiv ℝ (fun z => fderiv ℝ g z (Rotation.axis i)) x (Rotation.axis k) -
        F a.length a.label a.outer k i x *
          fderiv ℝ (fun z => fderiv ℝ g z (Rotation.axis j)) x (Rotation.axis k))) = 0

theorem Image.integral_test {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {F : Entries}
    (d : Image G Δ F) (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (g : Point 2 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hs : tsupport g ⊆ {x : Point 2 | Function.Injective (Fin.cons x y)})
    (i j : Fin 3) :
    (∫ x : Point 2, ∑ k : Fin 3,
      (F n l y k j x * fderiv ℝ (fun z => fderiv ℝ g z (Rotation.axis i)) x (Rotation.axis k) -
        F n l y k i x * fderiv ℝ (fun z => fderiv ℝ g z (Rotation.axis j)) x (Rotation.axis k))) =
      -(∫ x, (column F j n l y x * fderiv ℝ g x (Rotation.axis i) -
        column F i n l y x * fderiv ℝ g x (Rotation.axis j))) := by
  let U := {x : Point 2 | Function.Injective (Fin.cons x y)}
  have hU : IsOpen U := isOpen_separated y
  let e (a : Fin 3) (z : Point 2) := fderiv ℝ g z (Rotation.axis a)
  have he (a : Fin 3) : ContDiff ℝ 1 (e a) :=
    (hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hsub (a : Fin 3) : tsupport (e a) ⊆ tsupport g := tsupport_fderiv_apply_subset ℝ _
  have hF (a b : Fin 3) : ContDiffOn ℝ 1 (F n l y a b) U :=
    fun z hz => ((d.smooth hc hb l hz a b).of_le (by simp)).contDiffWithinAt
  let L (a b k : Fin 3) (z : Point 2) :=
    fderiv ℝ (F n l y k b) z (Rotation.axis k) * e a z
  let R (a b k : Fin 3) (z : Point 2) :=
    F n l y k b z * fderiv ℝ (e a) z (Rotation.axis k)
  have hL (a b k : Fin 3) : Integrable (L a b k) := by
    have hd := ((hF k b).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := Rotation.axis k))
    exact integrable_of_local_support hgc hs (hd.mul (he a).continuous.continuousOn)
      (tsupport_mul_subset_right.trans (hsub a))
  have hR (a b k : Fin 3) : Integrable (R a b k) := by
    have hd := ((he a).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Continuous fun _ : Point 2 => Rotation.axis k)
    exact integrable_of_local_support hgc hs ((hF k b).continuousOn.mul hd.continuousOn)
      (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ _).trans (hsub a)))
  have hp (a b k : Fin 3) : (∫ z, R a b k z) = -(∫ z, L a b k z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hL a b k) (hR a b k)
      (integrable_of_local_support hgc hs ((hF k b).continuousOn.mul (he a).continuous.continuousOn)
        (tsupport_mul_subset_right.trans (hsub a)))
      (fun z hz => ((hF k b).contDiffAt (hU.mem_nhds (hs (hsub a hz)))).differentiableAt one_ne_zero)
      (fun z _ => (he a).differentiable one_ne_zero z)
  have hcol (a b : Fin 3) : Integrable (fun z => column F b n l y z * e a z) := by
    simpa only [column, contraction, Finset.sum_mul] using integrable_finsetSum _
      (fun k _ => hL a b k)
  have hsum (a b : Fin 3) : (∫ z, ∑ k, R a b k z) =
      -(∫ z, column F b n l y z * e a z) := by
    simp only [column, contraction, Finset.sum_mul]
    rw [integral_finsetSum _ (fun k _ => hR a b k),
      integral_finsetSum _ (fun k _ => hL a b k), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => hp a b k
  change (∫ z, ∑ k, (R i j k z - R j i k z)) =
    -(∫ z, (column F j n l y z * e i z - column F i n l y z * e j z))
  simp only [Finset.sum_sub_distrib]
  rw [integral_sub (integrable_finsetSum _ (fun k _ => hR i j k))
      (integrable_finsetSum _ (fun k _ => hR j i k)),
    hsum i j, hsum j i, integral_sub (hcol i j) (hcol j i), neg_sub_neg, neg_sub]

theorem Orthogonal.closed {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {F : Entries}
    (h : Orthogonal F) (d : Image G Δ F) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) : Closed F := by
  intro a i j
  let U := {x : Point 2 | Function.Injective (Fin.cons x a.outer)}
  have hU : IsOpen U := isOpen_separated a.outer
  have hx : (0 : Point 2) ∈ U :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => exterior_ne a.outside k hk, a.outer_distinct⟩
  refine curl_free_of_tests (V := contraction (F a.length a.label a.outer)) hU
    (fun k z hz => ((d.column_smooth hc hb a.label hz k).of_le (by simp)).contDiffWithinAt)
    (fun g hg hgc hs a₁ a₂ => ?_) hx i j
  have hz := h a g hg hgc hs a₁ a₂
  rw [d.integral_test hc hb a.label a.outer g hg hgc hs a₁ a₂] at hz
  exact neg_eq_zero.mp hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
