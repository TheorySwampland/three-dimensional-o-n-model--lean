module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Increment

/-! An open region continues to contain the supports under nearby
dilations. On the two original supports a positive reserve absorbs
the change in the source. Off them nonnegativity suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Filter QFTInfra.Foundation
open scoped Topology

variable {D U : Set (Point 2)} {A B : Source} {W : RealTest} {c : ℝ}

theorem SupportedIn.sub_of_le (ha : SupportedIn D A) (hb : SupportedIn D B)
    (hle : ∀ i x, B i x ≤ A i x) : SupportedIn D (A - B) :=
  fun i => ⟨fun x => sub_nonneg.mpr (hle i x), (ha i).2.1.sub (hb i).2.1,
    (tsupport_sub ⇑(A i) ⇑(B i)).trans (Set.union_subset (ha i).2.2 (hb i).2.2)⟩

theorem continuous_inverse_point :
    Continuous (fun z : Spacing × Point 2 => z.1.val⁻¹ • z.2) :=
  ((continuous_subtypeVal.comp continuous_fst).inv₀ fun z => z.1.property.ne').smul
    continuous_snd

theorem SupportedIn.rescale_near (ha : SupportedIn D A) (ho : IsOpen D) :
    ∀ᶠ r in 𝓝 (⟨1, zero_lt_one⟩ : Spacing), SupportedIn D (rescale r A) := by
  unfold SupportedIn
  refine eventually_all.mpr fun i => ?_
  have hm : ∀ᶠ r in 𝓝 (⟨1, zero_lt_one⟩ : Spacing),
      ∀ y ∈ tsupport ⇑(A i), r.val⁻¹ • y ∈ D := by
    refine (ha i).2.1.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    exact (continuous_inverse_point.tendsto _).eventually
      (ho.mem_nhds (by simpa using (ha i).2.2 hy))
  filter_upwards [hm] with r hr
  refine ⟨fun x => mul_nonneg (pow_nonneg r.property.le _) ((ha i).1 _),
    ((ha i).2.1.comp_smul r.property.ne').smul_left (f := fun _ => r.val ^ 3), ?_⟩
  have ht : tsupport ⇑(rescale r A i) ⊆ (fun x => r.val • x) ⁻¹' tsupport ⇑(A i) :=
    (tsupport_mul_subset_right (f := fun _ => r.val ^ 3)
      (g := ⇑(A i) ∘ (fun x => r.val • x))).trans
      (tsupport_comp_subset_preimage _ (continuous_const_smul _))
  intro x hx
  simpa only [inv_smul_smul₀ r.property.ne'] using hr (r.val • x) (ht hx)

theorem increment_near (ho : IsOpen D) (ha : SupportedIn D A)
    (hw : SupportedIn D (fun _ => W)) (hu : IsOpen U) (huA : ∀ i, tsupport ⇑(A i) ⊆ U)
    (huW : ∀ x ∈ U, W x = 1) (hc : 0 < c) :
    ∀ᶠ r in 𝓝 (⟨1, zero_lt_one⟩ : Spacing),
      SupportedIn D (rescale r (A + fun _ => c • W) - A) := by
  have ht : Continuous (fun z : Spacing × Point 2 => z.1.val • z.2) :=
    (continuous_subtypeVal.comp continuous_fst).smul continuous_snd
  have hle : ∀ᶠ r in 𝓝 (⟨1, zero_lt_one⟩ : Spacing),
      ∀ i, ∀ x ∈ tsupport ⇑(A i), A i x ≤ rescale r (A + fun _ => c • W) i x := by
    refine eventually_all.mpr fun i => ?_
    refine (ha i).2.1.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have hm : Continuous (fun z : Spacing × Point 2 =>
        z.1.val ^ 3 * (A i (z.1.val • z.2) + c) - A i z.2) :=
      (((continuous_subtypeVal.comp continuous_fst).pow 3).mul
        (((A i).continuous.comp ht).add continuous_const)).sub ((A i).continuous.comp continuous_snd)
    filter_upwards [(ht.tendsto _).eventually (hu.mem_nhds (by simpa using huA i hx)),
      (hm.tendsto _).eventually_const_lt (by simpa using hc)] with z hz hh
    change A i z.2 ≤ z.1.val ^ 3 * (A i (z.1.val • z.2) + c * W (z.1.val • z.2))
    rw [huW _ hz, mul_one]
    exact (sub_pos.mp hh).le
  have hb : SupportedIn D (A + fun _ => c • W) := ha.add (hw.smul hc.le)
  filter_upwards [hb.rescale_near ho, hle] with r hr h
  refine hr.sub_of_le ha fun i x => ?_
  by_cases hx : x ∈ tsupport ⇑(A i)
  · exact h i x hx
  rw [image_eq_zero_of_notMem_tsupport hx]
  exact (hr i).1 x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
