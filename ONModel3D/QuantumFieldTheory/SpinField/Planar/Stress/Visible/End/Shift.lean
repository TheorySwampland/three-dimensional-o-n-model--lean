module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Triple
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CrossEdge

/-! Translation invariance of a joint smeared word paired with a
lowest vector. Both endpoint configurations avoid the origin. The
intermediate shift is handled on the connected translation domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} [Fintype ι] [Fintype κ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (Space Good state Lowest)

variable {v : Space G Δ} {x u : Point 2} {r : Spacing} {n : ℕ} {f : Fin n → RealTest}

/-- Scaling by one implements translations on ordinary windows. -/
def unitWidth : Spacing := ⟨1, zero_lt_one⟩

theorem placeTest_unit (Δ : ℝ) (u : Point 2) (f : RealTest) (y : Point 2) :
    placeTest Δ unitWidth u f (y + u) = f y := by
  simpa only [unitWidth, one_smul, Real.one_rpow, one_mul] using placeTest_image Δ unitWidth u f y

theorem shift_window (hc : G.IsConformal (fun _ => Δ)) (hv : Lowest v)
    (l : Fin n → Fin 2) (hf : Valid f) (hg : Valid (placeTest Δ unitWidth u ∘ f))
    (hu : ‖u‖ < 1/3) (hs : ∀ i, ∀ z ∈ tsupport ⇑(f i), radius z < 1/3) :
    ⟪v, window G Δ l f⟫_ℝ = ⟪v, window G Δ l (placeTest Δ unitWidth u ∘ f)⟫_ℝ := by
  rw [inner_window hc l hf, inner_window hc l hg]
  conv_rhs => rw [← integral_add_right_eq_self _ (fun _ : Fin n => u)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Function.comp_apply, placeTest_unit]
  by_cases h : (∏ i, f i (z i)) = 0
  · simp only [h, zero_mul]
  have hz (i : Fin n) : z i ∈ tsupport ⇑(f i) :=
    subset_tsupport _ (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)))
  have hzu : Good (fun i => z i + u) := by
    refine hg.good fun i => subset_tsupport _ (Function.mem_support.mpr ?_)
    simp only [Function.comp_apply, placeTest_unit]
    exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  exact congrArg ((∏ i, f i (z i)) * ·)
    (lowest_translate hc hv l (hf.good hz) (fun i => hs i _ (hz i)) hu hzu)

namespace Table

variable {A : Table ι} {B : Table κ}

omit [Fintype ι] [Fintype κ] in
theorem place_join (A : Table ι) (B : Table κ) (Δ : ℝ) (r : Spacing) (x : Point 2) :
    (A.join B).place Δ r x = (A.place Δ r x).join (B.place Δ r x) := map_join _ A B

omit [Fintype ι] in
theorem shift_approx (A : Table ι) (Δ : ℝ) (r : Spacing) (x u : Point 2) :
    (A.approx Δ r x).place Δ unitWidth u = A.approx Δ r (x + u) := by
  have he : width unitWidth r = r := Subtype.ext (one_mul r.val)
  rw [approx, place_mul, place_comp, he]
  simp only [unitWidth, one_smul]
  rfl

theorem shift_lowest (hc : G.IsConformal (fun _ => Δ)) (hv : Lowest v) (ha : A.valid)
    (hb : (A.place Δ unitWidth u).valid) (hu : ‖u‖ < 1/3)
    (hs : A.InRegion {z | radius z < 1/3}) :
    ⟪v, vector G Δ A⟫_ℝ = ⟪v, vector G Δ (A.place Δ unitWidth u)⟫_ℝ := by
  rw [vector, vector, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_smul_right]
  exact congrArg (A.coeff i * ·) (shift_window hc hv (A.term i).l (ha i) (u := u) (hb i) hu
    (fun j _ h => (hs i).subset j h))

theorem infinity_shift (hc : G.IsConformal (fun _ => Δ)) (hv : Lowest v)
    (hr : r.val ≤ 1/32) (ha : A.valid) (hb : B.valid)
    (hx : 1/8 < radius x) (hx' : radius x < 1/4) :
    infinity G Δ r A B v x 0 = infinity G Δ r A B v 0 (-x) := by
  have hsep : Separated x 0 :=
    ⟨by linarith, by simp [radius], by simpa only [sub_zero] using hx⟩
  have hn : Separated 0 (-x) := by
    refine ⟨hsep.right, ?_, ?_⟩
    · rw [Geometry.radius_neg]
      exact hsep.left
    · simpa only [zero_sub, neg_neg] using hx
  have hs : ((A.approx Δ r x).join (B.approx Δ r 0)).InRegion {z | radius z < 1/3} := by
    refine ((ha.punctured Δ r x).join (hb.punctured Δ r 0) (hsep.disjoint hr)).mono ?_
    rintro z (hz | hz)
    · exact show radius z < 1/3 by linarith [hz.2, Insertion.Wick.radius_comp z x]
    · have ht := hz.2
      rw [sub_zero] at ht
      exact show radius z < 1/3 by linarith
  have ha' := ha.pair_valid hb Δ hr hsep (Or.inr (by linarith)) (Or.inl rfl)
  have he : ((A.approx Δ r x).join (B.approx Δ r 0)).place Δ unitWidth (-x) =
      (A.approx Δ r 0).join (B.approx Δ r (-x)) := by
    rw [place_join, shift_approx, shift_approx, add_neg_cancel, zero_add]
  have hb' := ha.pair_valid hb Δ hr hn (Or.inl rfl)
    (Or.inr (by rw [Geometry.radius_neg]; linarith))
  have hu : ‖-x‖ < 1/3 := by
    rw [norm_neg]
    exact (Collision.norm_le_radius x).trans_lt (by
      change radius x < 1/3
      linarith)
  rw [infinity, infinity, ← he]
  exact shift_lowest hc hv ha' (he.symm ▸ hb') hu hs

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
