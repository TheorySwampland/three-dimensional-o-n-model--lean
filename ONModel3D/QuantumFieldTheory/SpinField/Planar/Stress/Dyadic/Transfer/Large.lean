module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Mixed

/-! Signed comparison on the enlarged patch. The estimate for long edges
is used on the difference of the two corrections. In particular, old
tuples next to an outer face need only an insertion estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample} {k : Label}
    {G P Q L : ℝ}

def PatchLong (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label) (G : ℝ) : Prop :=
  ∀ n : ℕ, n = 2 ∨ n = 3 →
    Chain.LongChange (N.largeTable W ν r ω k) (N.patchTable W ν r ω k)
      (N.oldEntry ω k) ν (N.depth k.1) n G

def longPrice (k : ℕ) : ℝ := 500 ^ 3 * scalePrice k

theorem longPrice_pos (k : ℕ) : 0 < longPrice k :=
  mul_pos (by norm_num) (scalePrice_pos k)

theorem signed_change (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (r : ℕ) (p : Part) (hG : 0 ≤ G) (hl : N.PatchLong W ν r ω k G)
    (he : Chain.MotionBound (N.largeTable W ν r ω k) ν p P)
    (hf : Chain.MotionBound (N.patchTable W ν r ω k) ν p Q) :
    Chain.ChangeBound (N.largeTable W ν r ω k) (N.patchTable W ν r ω k)
      (N.oldEntry ω k) ν (N.depth k.1) p
      (P + Q + longPrice N.k * N.depth k.1 ^ 12 * G) := by
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  obtain ⟨hS, hV, _⟩ := N.survey_bound W hν hc r ω k _ T.root
  obtain ⟨hT, hU, _⟩ := N.survey_bound W hν hc r ω k _ U.root
  have hm := N.depth_one k.1
  have hL : 1 ≤ 500 * N.depth k.1 := by linarith
  have hy : ∀ j, U.pos j = T.pos (N.oldEntry ω k j) := fun _ => rfl
  have hpos : ∀ i, ‖T.pos i‖ ≤ 500 * N.depth k.1 :=
    N.survey_pos W ν r (Finset.Subset.refl _) T.root
  have hb := Chain.ChangeBound.of_motion p hy hS hV hT hU he hf hL hpos hG
    (hl 2 (Or.inl rfl)) (hl 3 (Or.inr rfl))
  refine ⟨hb.integrable, hb.bound.trans (add_le_add le_rfl ?_)⟩
  have h := N.row_price (ω := ω) (k := k) hc (Finset.Subset.refl _) hG
  unfold longPrice
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (500:ℝ)^3)).trans_eq ?_)
  · exact le_of_eq (by ring)
  ring

theorem signed_wall_direct (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hg : Chain.ChangeBound (N.largeTable W ν r ω k) (N.patchTable W ν r ω k)
      (N.oldEntry ω k) ν (N.depth k.1) p G) (hL : 0 < L) :
    wallReading ν (total r (N.changes W ν p k.1 ω)) r ≤
      N.splitCost W ν p r ω k + 2 * G +
        (L * N.affineChange W ν r p ω k + speedPrice N.k W * N.depth k.1 ^ 4 / L) := by
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  obtain ⟨hS, hV, hs⟩ := N.survey_bound W hν hc r ω k _ T.root
  obtain ⟨hT, hU, ht⟩ := N.survey_bound W hν hc r ω k _ U.root
  have hx := N.total_split_le W hν hc p hr ha
  have hu := Chain.change_affine_bound (T := T) (U := U) (N.insertEquiv ω k) hν
    (N.depth_one k.1) (N.mark_zero W ν r ω k) (N.patch_pos W ν r ω k)
    hS hV hT hU hs ht (N.changes_integrable W hν hc (by omega) p k.1 ω) hx
    hg hL
  exact hu.trans (add_le_add le_rfl (add_le_add le_rfl
    (div_le_div_of_nonneg_right (N.speed_bound W hν hc r p ω k) hL.le)))

theorem signed_wall (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hm : N.MixedBound W ν r ω k G) (hl : N.PatchLong W ν r ω k G)
    (he : Chain.MotionBound (N.largeTable W ν r ω k) ν p P)
    (hf : Chain.MotionBound (N.patchTable W ν r ω k) ν p Q) (hL : 0 < L) :
    wallReading ν (total r (N.changes W ν p k.1 ω)) r ≤
      splitPrice N.k * N.depth k.1 ^ 15 * G +
        2 * (P + Q + longPrice N.k * N.depth k.1 ^ 12 * G) +
          (L * N.affineChange W ν r p ω k + speedPrice N.k W * N.depth k.1 ^ 4 / L) := by
  have hg := N.signed_change W hν hc r p hm.nonneg hl he hf
  exact (N.signed_wall_direct W hν hc p hr ha hg hL).trans
    (add_le_add (add_le_add (N.splitCost_le W hν hc p hm) le_rfl) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
