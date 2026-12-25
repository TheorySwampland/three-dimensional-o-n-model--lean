module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Join
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Splice

/-! The product of the times of one bridge at several sites is the measure of its ordered
cuts. The cut that comes first splits the bridge in two parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open scoped ENNReal
open Graph.Bridge

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq ι] {u v : E → I}
  {J : E → ℝ} {A : (I → ℝ) → ℝ≥0∞} {x : ι → I} {B : Finset ι}

/-- The time at a marked site. -/
def spent (x : ι → I) (k : ι) (T : I → ℝ) : ℝ≥0∞ := ENNReal.ofReal (T (x k))

omit [Fintype I] [DecidableEq I] [DecidableEq ι] in
theorem measurable_spent (x : ι → I) (k : ι) : Measurable (spent x k) :=
  (measurable_pi_apply (x k)).ennreal_ofReal

omit [Fintype I] [DecidableEq I] [DecidableEq ι] in
theorem measurable_spents (x : ι → I) (B : Finset ι) :
    Measurable fun T : I → ℝ => ∏ k ∈ B, spent x k T :=
  Finset.measurable_fun_prod _ fun k _ => measurable_spent x k

theorem link_nonneg (hJ : ∀ e, 0 ≤ J e) (y z : I) : ∀ᵐ T ∂link u v hJ y z, 0 ≤ T :=
  raw_nonneg (graph u v J hJ) (Pi.single y 1) (Pi.single z 1)

/-- One cut. -/
theorem link_cut (hJ : ∀ e, 0 ≤ J e) (y z o : I) (hA : Measurable A)
    (h₀ : ∀ T, T ∉ below 1 → A T = 0) :
    ∫⁻ T, ENNReal.ofReal (T o) * A T ∂link u v hJ y z =
      ∫⁻ T, ∫⁻ S, A (T + S) ∂link u v hJ o z ∂link u v hJ y o := by
  have hi : (below 1).indicator A = A := by
    funext T
    by_cases hT : T ∈ below 1
    · rw [indicator_of_mem hT]
    · rw [indicator_of_notMem hT, h₀ T hT]
  have h := raw_cut (graph u v J hJ) (Pi.single y 1) (Pi.single z 1) o hA
  rw [hi, raw_swap _ (Pi.single z 1)] at h
  exact h

omit [Fintype I] [DecidableEq I] [DecidableEq ι] in
theorem shift_zero (h₀ : ∀ T, T ∉ below 1 → A T = 0) {S : I → ℝ} (hS : 0 ≤ S) (T : I → ℝ)
    (hT : T ∉ below 1) : A (S + T) = 0 :=
  h₀ _ fun h => hT fun y => (le_add_of_nonneg_left (hS y)).trans_lt (h y)

omit [Fintype I] [DecidableEq I] in
theorem spents_add (x : ι → I) (B : Finset ι) {T S : I → ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) :
    ∏ k ∈ B, spent x k (T + S) =
      ∑ C ∈ B.powerset, (∏ k ∈ C, spent x k T) * ∏ k ∈ B \ C, spent x k S := by
  rw [← Finset.prod_add]
  exact Finset.prod_congr rfl fun k _ => ENNReal.ofReal_add (hT _) (hS _)

/-- One cut of a product of times: the other marks are distributed over the two parts. -/
theorem link_split (hJ : ∀ e, 0 ≤ J e) (y z : I) (k : ι) (B : Finset ι) (hA : Measurable A)
    (h₀ : ∀ T, T ∉ below 1 → A T = 0) :
    ∫⁻ T, spent x k T * ((∏ l ∈ B, spent x l T) * A T) ∂link u v hJ y z =
      ∑ C ∈ B.powerset, ∫⁻ S, (∏ l ∈ B \ C, spent x l S) *
        ∫⁻ T, (∏ l ∈ C, spent x l T) * A (T + S) ∂link u v hJ y (x k) ∂link u v hJ (x k) z := by
  have hs : Measurable fun p : (I → ℝ) × (I → ℝ) => A (p.1 + p.2) :=
    hA.comp (measurable_fst.add measurable_snd)
  have hC (C : Finset ι) : Measurable fun p : (I → ℝ) × (I → ℝ) =>
      (∏ l ∈ C, spent x l p.1) * (∏ l ∈ B \ C, spent x l p.2) * A (p.1 + p.2) :=
    (((measurable_spents x C).comp measurable_fst).mul
      ((measurable_spents x _).comp measurable_snd)).mul hs
  have hcut := link_cut (u := u) (v := v) (A := fun T => (∏ l ∈ B, spent x l T) * A T) hJ y z (x k)
    ((measurable_spents x B).mul hA) fun T hT => by rw [h₀ T hT, mul_zero]
  refine hcut.trans ?_
  have h1 : ∫⁻ T, ∫⁻ S, (∏ l ∈ B, spent x l (T + S)) * A (T + S)
      ∂link u v hJ (x k) z ∂link u v hJ y (x k) =
      ∫⁻ T, ∫⁻ S, ∑ C ∈ B.powerset, (∏ l ∈ C, spent x l T) *
        (∏ l ∈ B \ C, spent x l S) * A (T + S)
          ∂link u v hJ (x k) z ∂link u v hJ y (x k) := by
    refine lintegral_congr_ae ?_
    filter_upwards [link_nonneg (u := u) (v := v) hJ y (x k)] with T hT
    refine lintegral_congr_ae ?_
    filter_upwards [link_nonneg (u := u) (v := v) hJ (x k) z] with S hS
    rw [← Finset.sum_mul]
    exact congrArg (· * _) (spents_add x B hT hS)
  have h2 (T : I → ℝ) := lintegral_finsetSum (μ := link u v hJ (x k) z) B.powerset
    (f := fun C S => (∏ l ∈ C, spent x l T) * (∏ l ∈ B \ C, spent x l S) * A (T + S))
    fun C _ => (hC C).comp measurable_prodMk_left
  rw [h1]
  simp only [h2]
  rw [lintegral_finsetSum _ fun C _ => (hC C).lintegral_prod_right']
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [lintegral_lintegral_swap (hC C).aemeasurable]
  refine lintegral_congr fun S => ?_
  have hm : Measurable fun T : I → ℝ => (∏ l ∈ C, spent x l T) * A (T + S) :=
    (measurable_spents x C).mul (hA.comp (measurable_id.add_const S))
  refine Eq.trans (lintegral_congr fun T => ?_) (lintegral_const_mul _ hm)
  ring

/-- The nonempty sets with a first element. -/
theorem sum_first {R : Type*} [AddCommMonoid R] (D : Finset ι) (K : ι → Finset ι → R) :
    ∑ C ∈ D.powerset.erase ∅, ∑ j ∈ C, K j (C.erase j) =
      ∑ j ∈ D, ∑ C ∈ (D.erase j).powerset, K j C := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C, j⟩ hp
    obtain ⟨hC, hj⟩ := Finset.mem_sigma.mp hp
    have hC' := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hC)
    exact Finset.mem_sigma.mpr ⟨hC' hj, Finset.mem_powerset.mpr (Finset.erase_subset_erase _ hC')⟩
  · rintro ⟨j, C⟩ hp
    obtain ⟨hj, hC⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.insert_nonempty _ _).ne_empty,
      Finset.mem_powerset.mpr (Finset.insert_subset hj
        ((Finset.mem_powerset.mp hC).trans (Finset.erase_subset _ _)))⟩,
      Finset.mem_insert_self _ _⟩
  · rintro ⟨C, j⟩ hp
    simp [Finset.insert_erase (Finset.mem_sigma.mp hp).2]
  · rintro ⟨j, C⟩ hp
    have hj : j ∉ C := fun h => Finset.notMem_erase j D
      (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2 h)
    simp [Finset.erase_insert hj]
  · rintro ⟨C, j⟩ _
    rfl

/-- The mark that comes first splits the bridge. -/
theorem first_mark (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (hB : B.Nonempty) (y z : I)
    (hA : Measurable A) (h₀ : ∀ T, T ∉ below 1 → A T = 0) :
    ∫⁻ T, (∏ l ∈ B, spent x l T) * A T ∂link u v hJ y z =
      ∑ j ∈ B, ∫⁻ T, ∫⁻ S, (∏ l ∈ B.erase j, spent x l S) * A (T + S)
        ∂link u v hJ (x j) z ∂link u v hJ y (x j) := by
  induction B using Finset.strongInductionOn generalizing y z A with
  | _ B ih =>
    obtain ⟨k, hk⟩ := hB
    set D := B.erase k with hD
    let K (j : ι) (C : Finset ι) : ℝ≥0∞ := ∫⁻ T, ∫⁻ S, (∏ l ∈ D.erase j \ C, spent x l S) *
      ∫⁻ U, (∏ l ∈ C, spent x l U) * A (T + (U + S)) ∂link u v hJ (x j) (x k)
        ∂link u v hJ (x k) z ∂link u v hJ y (x j)
    have hinner (C : Finset ι) (j : ι) : Measurable fun p : (I → ℝ) × (I → ℝ) =>
        ∫⁻ U, (∏ l ∈ C, spent x l U) * A (p.1 + (U + p.2)) ∂link u v hJ (x j) (x k) := by
      refine Measurable.lintegral_prod_right' (f := fun r : ((I → ℝ) × (I → ℝ)) × (I → ℝ) =>
        (∏ l ∈ C, spent x l r.2) * A (r.1.1 + (r.2 + r.1.2))) ?_
      exact ((measurable_spents x C).comp measurable_snd).mul (hA.comp
        ((measurable_fst.comp measurable_fst).add (measurable_snd.add
          (measurable_snd.comp measurable_fst))))
    have hleft : ∫⁻ T, (∏ l ∈ B, spent x l T) * A T ∂link u v hJ y z =
        ∑ C ∈ D.powerset, ∫⁻ S, (∏ l ∈ D \ C, spent x l S) *
          ∫⁻ T, (∏ l ∈ C, spent x l T) * A (T + S) ∂link u v hJ y (x k) ∂link u v hJ (x k) z := by
      rw [← link_split hJ y z k D hA h₀]
      refine lintegral_congr fun T => ?_
      rw [← Finset.mul_prod_erase B _ hk, mul_assoc]
    have hpart (C : Finset ι) (hC : C ⊆ D) (hne : C.Nonempty) :
        ∫⁻ S, (∏ l ∈ D \ C, spent x l S) *
          ∫⁻ T, (∏ l ∈ C, spent x l T) * A (T + S) ∂link u v hJ y (x k) ∂link u v hJ (x k) z =
        ∑ j ∈ C, K j (C.erase j) := by
      have h1 : ∀ᵐ S ∂link u v hJ (x k) z, (∏ l ∈ D \ C, spent x l S) *
          ∫⁻ T, (∏ l ∈ C, spent x l T) * A (T + S) ∂link u v hJ y (x k) =
          ∑ j ∈ C, ∫⁻ T, (∏ l ∈ D \ C, spent x l S) *
            ∫⁻ U, (∏ l ∈ C.erase j, spent x l U) * A (T + (U + S)) ∂link u v hJ (x j) (x k)
              ∂link u v hJ y (x j) := by
        filter_upwards [link_nonneg (u := u) (v := v) hJ (x k) z] with S hS
        rw [ih C (hC.trans_ssubset (Finset.erase_ssubset hk)) hne y (x k)
          (A := fun T => A (T + S)) (hA.comp (measurable_id.add_const S)) fun T hT => by
            rw [add_comm]; exact shift_zero h₀ hS T hT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm : Measurable fun T : I → ℝ => ∫⁻ U, (∏ l ∈ C.erase j, spent x l U) *
            A (T + (U + S)) ∂link u v hJ (x j) (x k) :=
          (hinner (C.erase j) j).comp (measurable_id.prodMk measurable_const)
        simp only [add_assoc]
        exact (lintegral_const_mul _ hm).symm
      rw [lintegral_congr_ae h1, lintegral_finsetSum _ fun j _ => ?_]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun T => ?_
          rw [show D \ C = D.erase j \ C.erase j by
            ext l
            simp only [Finset.mem_sdiff, Finset.mem_erase]
            refine ⟨fun h => ⟨⟨fun he => h.2 (he ▸ hj), h.1⟩, fun h' => h.2 h'.2⟩,
              fun h => ⟨h.1.2, fun h' => h.2 ⟨h.1.1, h'⟩⟩⟩]
        · exact (((measurable_spents x _).comp measurable_fst).mul
            ((hinner (C.erase j) j).comp measurable_swap)).aemeasurable
      · exact Measurable.lintegral_prod_right' (f := fun p : (I → ℝ) × (I → ℝ) =>
          (∏ l ∈ D \ C, spent x l p.1) * ∫⁻ U, (∏ l ∈ C.erase j, spent x l U) *
            A (p.2 + (U + p.1)) ∂link u v hJ (x j) (x k))
          (((measurable_spents x _).comp measurable_fst).mul
            ((hinner (C.erase j) j).comp measurable_swap))
    have hright (j : ι) (hj : j ∈ D) :
        ∫⁻ T, ∫⁻ S, (∏ l ∈ B.erase j, spent x l S) * A (T + S)
          ∂link u v hJ (x j) z ∂link u v hJ y (x j) = ∑ C ∈ (D.erase j).powerset, K j C := by
      have hkj : k ∈ B.erase j := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, hk⟩
      rw [← lintegral_finsetSum _ fun C _ => Measurable.lintegral_prod_right'
        (f := fun p : (I → ℝ) × (I → ℝ) => (∏ l ∈ D.erase j \ C, spent x l p.2) *
          ∫⁻ U, (∏ l ∈ C, spent x l U) * A (p.1 + (U + p.2)) ∂link u v hJ (x j) (x k))
        (((measurable_spents x _).comp measurable_snd).mul (hinner C j))]
      refine lintegral_congr_ae ?_
      filter_upwards [link_nonneg (u := u) (v := v) hJ y (x j)] with T hT
      rw [← link_split hJ (x j) z k (D.erase j) (A := fun S => A (T + S))
        (hA.comp (measurable_const_add T)) (shift_zero h₀ hT)]
      refine lintegral_congr fun S => ?_
      rw [← Finset.mul_prod_erase (B.erase j) _ hkj, mul_assoc, Finset.erase_right_comm]
    rw [hleft, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset D),
      ← Finset.add_sum_erase _ _ hk]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Finset.sdiff_empty, Finset.prod_empty, one_mul]
      rw [lintegral_lintegral_swap (((measurable_spents x D).comp measurable_snd).mul
        (hA.comp (measurable_fst.add measurable_snd))).aemeasurable]
      exact lintegral_congr fun S => (lintegral_const_mul _
        (hA.comp (measurable_id.add_const S))).symm
    · rw [Finset.sum_congr rfl hright, Finset.sum_congr rfl fun C hC => hpart C
        (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hC))
        (Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hC)),
        sum_first D K]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
