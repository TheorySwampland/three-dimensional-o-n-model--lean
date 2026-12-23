module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Schur

/-! The form of two plain legs in the scaling limit, obtained from the one mark form of the free boxes, and the positivity of a leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Pair (profile)
open Harmonic.Spatial (point index)
open Long.Cone.Order (near cross lean near_lean cross_lean cross_nonpos near_nonneg)
open Qualification (amplitude amplitude_pos)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b : Point 2 → ℝ} {x : Point 2} {Λ : Finset Site} {n : ℕ}

section Counts
variable {I : Type} [DecidableEq I] (i j x : I)

theorem cross_counts : pos crossLabel (Sum.elim ![i,j] fun _ => x) = Pi.single j 1+Pi.single i 1 ∧
    neg crossLabel (Sum.elim ![i,j] fun _ => x) = Pi.single x 1+Pi.single x 1 := by
  constructor
  · simp [pos,crossLabel,up,Fin.sum_univ_two,Fintype.sum_sum_type]; abel
  · simp [neg,crossLabel,down,up,Harmonic.Label.flip,Fin.sum_univ_two,Fintype.sum_sum_type]; ring

theorem arm_counts : pos armLabel (Sum.elim (fun _ => i) fun _ => x) = Pi.single i 1 ∧
    neg armLabel (Sum.elim (fun _ => i) fun _ => x) = Pi.single x 1 := by
  constructor
  · simp [pos,armLabel,up]
  · simp [neg,armLabel,down,up,Harmonic.Label.flip]
end Counts

/-- The leg in the box as a reading. -/
theorem near_reading (a : Point 2 → ℝ) (x : ↥Λ) : near (freeGraph betaChi_pos.le Λ) 1 x (inside Λ (leg ν n a)) =
    reading Λ ν n (fun _ : Unit => a) armLabel fun _ => x := by
  rw [near,reading,← (Equiv.funUnique Unit ↥Λ).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_unique]
  refine congrArg₂ (·*·) rfl ?_
  rw [← Sector.residual_single]
  exact congrArg₂ (Sector.residual _ 1) (arm_counts i x).1.symm (arm_counts i x).2.symm

/-- The pair of legs in the box as a reading. -/
theorem cross_reading (a b : Point 2 → ℝ) (x : ↥Λ) :
    cross (freeGraph betaChi_pos.le Λ) 1 x (inside Λ (leg ν n a)) (inside Λ (leg ν n b)) =
      reading Λ ν n ![a,b] crossLabel (fun _ => x)/2 := by
  rw [cross,reading]
  simp only [sum_cons,sum_none]
  refine congrArg (·/2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [Fin.prod_univ_two]
  refine congrArg₂ (·*·) rfl ?_
  rw [← Sector.residual_pair _ (by exact zero_le_one)]
  exact congrArg₂ (Sector.residual _ 1) (cross_counts i j x).1.symm (cross_counts i j x).2.symm

variable (W : World ν η U v)
include W

theorem leg_pos (hb : Leg t b) (h₀ : b ≠ 0) (hx : ‖x‖ < t) : 0 < gaze ν U v (fun _ : Unit => b) armLabel fun _ => x := by
  obtain ⟨hi,he⟩ := leg_profile W hb hx
  rw [he]
  have hp (q : Point 2) (hq : b q ≠ 0) : 0 < profile ν (U:Filter ι) v .magnetic (q-x) :=
    Harmonic.Pair.profile_pos W.joint .magnetic (sub_ne_zero.mpr (leg_ne hb hq hx))
  have hn : 0 ≤ fun q => b q*profile ν (U:Filter ι) v .magnetic (q-x) := fun q => by
    by_cases hq : b q = 0
    · simp [hq]
    · exact mul_nonneg (hb.nonneg q) (hp q hq).le
  rw [integral_pos_iff_support_of_nonneg hn hi]
  have hs : (Function.support fun q => b q*profile ν (U:Filter ι) v .magnetic (q-x)) = Function.support b := by
    ext q
    simp only [Function.mem_support]
    exact ⟨left_ne_zero_of_mul,fun hq => mul_ne_zero hq (hp q hq).ne'⟩
  rw [hs]
  exact (hb.continuous.isOpen_support).measure_pos _ (Function.support_nonempty_iff.mpr h₀)

/-- The form of two plain legs. -/
theorem plain_limit (ha : Leg t a) (hb : Leg t b) (hx : ‖x‖ < t) :
    let A := fun c : Point 2 → ℝ => gaze ν U v (fun _ : Unit => c) armLabel fun _ => x
    A b^2*(legsValue ν U v a a x/2)-2*A a*A b*(legsValue ν U v a b x/2)+A a^2*(legsValue ν U v b b x/2) ≤ 0 := by
  intro A
  by_cases h₀ : b = 0
  · have h₁ : A b = 0 := by
      have := gaze_one_smul (ν := ν) (U := U) (v := v) (a := b) (q := armLabel) (Z := fun _ : Unit => x) 0
      rw [zero_smul,zero_mul] at this
      change gaze ν U v (fun _ : Unit => b) armLabel (fun _ => x) = 0
      rw [h₀]; exact this
    have h₂ : legsValue ν U v b b x = 0 := by
      have := legs_smul (ν := ν) (U := U) (v := v) 0 b b x
      rw [zero_smul,zero_mul] at this
      nth_rw 1 [h₀]; exact this
    rw [h₁,h₂]
    simp
  have hν := W.joint.free
  have hv := W.joint.grows
  obtain ⟨M,L,hB⟩ := ha.bump_pair hb
  have hBa : Bump a M L := hB 0
  have hBb : Bump b M L := hB 1
  obtain ⟨R,hR⟩ := exists_nat_ge t
  have pr {c d : Point 2 → ℝ} (hc : Bump c M L) (hd : Bump d M L) (k : Fin 2) : Bump (![c,d] k) M L := by
    fin_cases k; exacts [hc,hd]
  obtain ⟨Λ₁,h₁⟩ := reading_boxes (U := U) hν hv (fun _ : Unit => hBa) armLabel R
  obtain ⟨Λ₂,h₂⟩ := reading_boxes (U := U) hν hv (fun _ : Unit => hBb) armLabel R
  obtain ⟨Λ₃,h₃⟩ := reading_boxes (U := U) hν hv (pr hBa hBa) crossLabel R
  obtain ⟨Λ₄,h₄⟩ := reading_boxes (U := U) hν hv (pr hBa hBb) crossLabel R
  obtain ⟨Λ₅,h₅⟩ := reading_boxes (U := U) hν hv (pr hBb hBb) crossLabel R
  let z : ι → Site := fun i => index (v i) x
  have hz : Tendsto (fun i => point (v i) (z i)) U (nhds x) := Harmonic.Spatial.grid_limit hv tendsto_const_nhds
  have hbox : ∀ᶠ i in U, z i ∈ box (R*2^(v i)) := (hz.norm.eventually (gt_mem_nhds hx)).mono fun i hi =>
    in_box (hi.le.trans hR)
  let Ω : Fin 6 → ι → Finset Site := ![Λ₁,Λ₂,Λ₃,Λ₄,Λ₅,fun i => {z i}]
  let Λ : ι → Finset Site := fun i => Finset.univ.biUnion fun j => Ω j i
  have hΩ (j : Fin 6) (i : ι) : Ω j i ⊆ Λ i := Finset.subset_biUnion_of_mem (fun j => Ω j i) (Finset.mem_univ j)
  let y : ∀ i, ↥(Λ i) := fun i => ⟨z i,hΩ 5 i (Finset.mem_singleton_self _)⟩
  have s₁ := h₁ Λ (.of_forall (hΩ 0)) ι U id tendsto_id y hbox _ ((good_leg W ha).limit _ (spots_one hx) (fun i _ => z i) fun _ => hz)
  have s₂ := h₂ Λ (.of_forall (hΩ 1)) ι U id tendsto_id y hbox _ ((good_leg W hb).limit _ (spots_one hx) (fun i _ => z i) fun _ => hz)
  have s₃ := h₃ Λ (.of_forall (hΩ 2)) ι U id tendsto_id y hbox _ ((good_legs W ha ha).limit _ (spots_one hx) (fun i _ => z i) fun _ => hz)
  have s₄ := h₄ Λ (.of_forall (hΩ 3)) ι U id tendsto_id y hbox _ ((good_legs W ha hb).limit _ (spots_one hx) (fun i _ => z i) fun _ => hz)
  have s₅ := h₅ Λ (.of_forall (hΩ 4)) ι U id tendsto_id y hbox _ ((good_legs W hb hb).limit _ (spots_one hx) (fun i _ => z i) fun _ => hz)
  have hpos := leg_pos W hb h₀ hx
  have hl := (((s₂.pow 2).mul (s₃.div_const 2)).sub (((s₁.const_mul 2).mul s₂).mul (s₄.div_const 2))).add
    ((s₁.pow 2).mul (s₅.div_const 2))
  refine le_of_tendsto hl ?_
  filter_upwards [s₂.eventually (lt_mem_nhds hpos)] with i hi
  have n₁ : 0 < Harmonic.norm ν (2^(v i)) (armLabel ∘ Sum.inr) := Harmonic.norm_pos hν _ _
  have n₂ : 0 < Harmonic.norm ν (2^(v i)) (crossLabel ∘ Sum.inr) := Harmonic.norm_pos hν _ _
  have g : (0 : ↥(Λ i) → ℝ) ≤ 1 := zero_le_one
  have w₂ : 0 ≤ inside (Λ i) (leg ν (v i) b) := fun y => leg_nonneg hν hBb y.val
  have hn : 0 < near (freeGraph betaChi_pos.le (Λ i)) 1 (y i) (inside (Λ i) (leg ν (v i) b)) := by
    rw [near_reading]
    exact (div_pos_iff_of_pos_right n₁).mp hi
  have key := cross_nonpos (freeGraph betaChi_pos.le (Λ i)) g w₂ hn (near_lean _ (inside (Λ i) (leg ν (v i) b))
    (inside (Λ i) (leg ν (v i) a)))
  rw [cross_lean,near_reading,near_reading,cross_reading,cross_reading,cross_reading] at key
  have hcomm : reading (Λ i) ν (v i) ![b,a] crossLabel (fun _ => y i) = reading (Λ i) ν (v i) ![a,b] crossLabel fun _ => y i := by
    have := Long.Cone.Order.cross_comm (freeGraph betaChi_pos.le (Λ i)) 1 (y i) (inside (Λ i) (leg ν (v i) b))
      (inside (Λ i) (leg ν (v i) a))
    rw [cross_reading,cross_reading] at this
    linarith only [this]
  rw [hcomm] at key
  have h₇ := div_nonpos_of_nonpos_of_nonneg key (mul_nonneg (sq_nonneg (Harmonic.norm ν (2^(v i)) (armLabel ∘ Sum.inr))) n₂.le)
  refine le_of_eq_of_le ?_ h₇
  simp only [id]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
