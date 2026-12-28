module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Run

/-! Real entrance at a parent cell with an arbitrary initial radius
table. The old height weight is fixed at the entrance vertex, while
the next test sees the full word from that vertex onwards. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open NonGaussian Budget NonGaussian.Bridge NonGaussian.Height
open NonGaussian.Height.Experiment (cell parent)
open NonGaussian.Height.Wave (Space Coeff)
open scoped ENNReal

variable {I E Ω : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {a : I} {T : Finset I}
    {loc : I → Site} {K A r : ℝ} {L : List Segment} {s : Segment}
    {V : I → List I → ℝ≥0∞} {R : ℝ≥0∞}

omit [Fintype I] [DecidableEq I] in
theorem chance_drop {θ : ℝ} {b : I} {p w : List I} {F : Space → ℝ}
    (hK : 8 ≤ K) (hs : s.u ≤ s.v)
    (hp : ∀ i ∈ p, ¬enlarged K s.v (loc b) (loc i)) :
    Displace.chance loc K A θ r s F b (p ++ w) = Displace.chance loc K A θ r s F b w := by
  unfold Displace.chance Trial.keepChance
  exact congrArg (fun S : Set Coeff =>
    ENNReal.ofReal r + ENNReal.ofReal (1-r) * Normal.law S)
    (Set.ext fun _ => screen_drop_parent hK hs hp)

/-- A loss for the remaining row, uniformly over its genuine entrance
states, holds for the entire weighted row on the original graph. -/
theorem over_cells (hq : 0 ≤ q) (hK : 8 ≤ K)
    (ho : ∀ t ∈ L, s.v ≤ t.u ∧ t.u ≤ t.v)
    (ha : ∀ x ∈ T, ¬parent loc K s x a)
    (hd : ∀ b ∈ T, ∀ p w : List I,
      (∀ j ∈ p, ¬enlarged K s.v (loc b) (loc j)) → V b (p ++ w) = V b w)
    (h : ∀ x ∈ T, ∀ j u, Entered g q (parent loc K s x) j u →
      row g u j (cell loc s T x) V ≤ R * row g u j (cell loc s T x) 1)
    (F D : Segment → Ω → Space → ℝ) (ω : Ω) :
    let W := fun b w => Height.weight r L (test loc K A F D) b w ω
    row g q a T (fun b w => W b w * V b w) ≤ R * row g q a T W := by
  intro W
  have partition (Y : I → List I → ℝ≥0∞) :
      (∑ y ∈ T.image (fun i => tile s.v (loc i)),
        row g q a (T.filter fun i => tile s.v (loc i) = y) Y) = row g q a T Y :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩) _
  rw [← partition (fun b w => W b w * V b w),← partition W,Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have he (b) (hb : b ∈ cell loc s T x) : tile s.v (loc b) = tile s.v (loc x) :=
    (Finset.mem_filter.mp hb).2
  have hp (b) (hb : b ∈ cell loc s T x) : parent loc K s x b :=
    (enlarged_congr (he b hb)).mp (enlarged_self (by linarith only [hK]) _ _)
  have hw (b) (hb : b ∈ cell loc s T x) (u : Entry (parent loc K s x)) (v : List I) :
      W b (u.word v) = W x (u.word []) := by
    rw [show u.word v = u.word [] ++ v by simp [Cut.word]]
    exact weight_at_arrival (by linarith only [hK]) ho (he b hb)
      ⟨u.val.2,by simp [Cut.word],(enlarged_congr (he b hb)).mpr u.property.1⟩
  refine row_compare g hq (ha x hx) _ _ hp _ _ _ _ (fun u => W x (u.word [])) R ?_ ?_ (h x hx)
  · intro b hb u v
    rw [hw b hb]
    exact congrArg (W x (u.word []) * ·) (hd b (Finset.mem_filter.mp hb).1 _ _
      (fun j hj hj' => u.property.2.1 j hj ((enlarged_congr (he b hb)).mp hj')))
  · intro b hb u v
    simp only [hw b hb,Pi.one_apply,mul_one,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

/-! A single short wave on an arbitrary initial chart. Its amplitude
parameter is fixed independently of the lengths of the selected segments. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open NonGaussian Budget NonGaussian.Height NonGaussian.Height.Wave MeasureTheory
open NonGaussian.Height.Experiment
  (old_order past_eq measurable_replaceAt average_factor refresh law)
open scoped ENNReal

variable {X : ℕ → ℝ} {η K A δ r : ℝ} {k₀ k J N M : ℕ} {s : Segment}
    {L T : List Segment} {I : Type} {loc : I → Site} {b : I} {w : List I}
    {F : Space → ℝ}

theorem prior_level (hL : Admissible X η k₀ k J N (L ++ s::T))
    (hk₀ : 0 < k₀) (hk : 0 < k) {R : List Segment} (hR : R.Sublist L)
    (ω : Experiment.Table) (c : Coeff) :
    Surface.level F (Function.update ω s.v c) δ M k R = Surface.level F ω δ M k R := by
  have h := Surface.Run.of_admissible
    (hL.sublist (hR.trans (List.sublist_append_left L (s::T)))) hk₀ hk
  refine h.level_congr ?_ δ M F
  intro t ht j hj _
  have hu := (old_order hL hk₀ hk t (hR.subset ht)).1
  exact Function.update_of_ne (by omega) _ _

theorem prior_weight (hL : Admissible X η k₀ k J N (L ++ s::T))
    (hk₀ : 0 < k₀) (hk : 0 < k) (ω : Experiment.Table) (c : Coeff) :
    let H := Surface.events F loc K A δ M k (L ++ s::T)
    Height.weight r L H b w (Function.update ω s.v c) = Height.weight r L H b w ω := by
  refine weight_congr fun t ht => ?_
  obtain ⟨P,Q,he⟩ := List.mem_iff_append.mp ht
  have hp : Admissible X η k₀ k J N (P ++ t :: (Q ++ s::T)) := by
    simpa only [he,List.append_assoc,List.cons_append] using hL
  have hpre : P.Sublist L := by rw [he]; exact List.sublist_append_left _ _
  have hend : (P ++ [t]).Sublist L := by
    rw [he,show P ++ t::Q = (P ++ [t]) ++ Q by simp]
    exact List.sublist_append_left _ _
  simp only [Surface.events,test,Set.mem_ofPred_eq,Surface.value,Surface.slope,he,
    List.append_assoc,List.cons_append,past_eq hp hk₀ hk,
    prior_level hL hk₀ hk hpre ω c, prior_level hL hk₀ hk hend ω c]

theorem fresh_wave (hL : Admissible X η k₀ k J N (L ++ s::T))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hs : s.long = false) (ω : Experiment.Table) (c : Coeff) :
    Surface.value F δ M k (L ++ s::T) s (Function.update ω s.v c) =
      Surface.level F ω δ M k L ∘ phi c (1/(M:ℝ)^2) (2^s.v) := by
  rw [Surface.value,past_eq hL hk₀ hk,Surface.level_last,
    prior_level hL hk₀ hk (List.Sublist.refl L) ω c]
  funext x
  simp [amplitude,layers,hs,block_succ]

/-- Integrating exactly the new coefficient gives the ordinary local
chance with the old derivative, and preserves every previous factor. -/
theorem one_update (hL : Admissible X η k₀ k J N (L ++ s::T))
    (hF : Continuous F) (hk₀ : 0 < k₀) (hk : 0 < k) (hs : s.long = false)
    (hr : 0 ≤ r) (ω : Experiment.Table) :
    let H := Surface.events F loc K A δ M k (L ++ s::T)
    (∫⁻ c, Height.weight r (L ++ [s]) H b w (Function.update ω s.v c) ∂Normal.law) =
      Height.weight r L H b w ω *
        Displace.chance loc K A (1/(M:ℝ)^2) (reserve r s) s (Surface.level F ω δ M k L) b w := by
  intro H
  let S := {c : Coeff | Function.update ω s.v c ∈ H s b w}
  have hm : MeasurableSet S :=
    (Surface.measurable_events_of_continuous hF loc K A δ M k (L ++ s::T) s b w).preimage
      ((measurable_replaceAt s.v).comp (measurable_const.prodMk measurable_id))
  have he (c : Coeff) : Height.weight r (L ++ [s]) H b w (Function.update ω s.v c) =
      Height.weight r L H b w ω * retain (ENNReal.ofReal (reserve r s)) (c ∈ S) := by
    rw [show Height.weight r (L ++ [s]) H b w (Function.update ω s.v c) =
      Height.weight r L H b w (Function.update ω s.v c) *
        retain (ENNReal.ofReal (reserve r s)) (c ∈ S) by
        simp only [Height.weight,List.map_append,List.prod_append,List.map_cons,List.map_nil,
          List.prod_cons,List.prod_nil,mul_one]; rfl]
    exact congrArg (· * retain (ENNReal.ofReal (reserve r s)) (c ∈ S))
      (prior_weight hL hk₀ hk ω c)
  have hS : S = {c | screen loc K A s
      (Surface.level F ω δ M k L ∘ phi c (1/(M:ℝ)^2) (2^s.v))
      ‖fderiv ℝ (Surface.level F ω δ M k L) (center s.v (loc b))‖ (loc b) w} := by
    ext c
    simp only [S,H,Surface.events,test,Set.mem_ofPred_eq,
      fresh_wave hL hk₀ hk hs ω c,Surface.slope,past_eq hL hk₀ hk,
      prior_level hL hk₀ hk (List.Sublist.refl L) ω c]
  simp_rw [he]
  have hle := ((hL.valid s (by simp)).lt hk₀ hk).le
  rw [lintegral_const_mul _ (measurable_retain hm _),average_factor hm
    (reserve_pos r s).le (reserve_le_one hr hle),hS]
  rfl

theorem update_integral (hL : Admissible X η k₀ k J N (L ++ s::T))
    (hF : Continuous F) (hk₀ : 0 < k₀) (hk : 0 < k) (hs : s.long = false) (hr : 0 ≤ r) :
    let H := Surface.events F loc K A δ M k (L ++ s::T)
    let Y := fun ω : Experiment.Table => Height.weight r L H b w ω *
      Displace.chance loc K A (1/(M:ℝ)^2) (reserve r s) s (Surface.level F ω δ M k L) b w
    Measurable Y ∧ (∫⁻ ω, Height.weight r (L ++ [s]) H b w ω ∂law) = ∫⁻ ω, Y ω ∂law := by
  intro H Y
  have hm : Measurable (Height.weight r (L ++ [s]) H b w) :=
    measurable_weight fun _ _ => Surface.measurable_events_of_continuous hF ..
  have he : Y = fun ω => ∫⁻ c, Height.weight r (L ++ [s]) H b w (Function.update ω s.v c) ∂Normal.law :=
    funext fun ω => (one_update hL hF hk₀ hk hs hr ω).symm
  rw [he]
  exact ⟨(hm.comp (measurable_replaceAt s.v)).lintegral_prod_right',refresh s.v hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

/-! Apply the ordinary displacement estimate at each genuine entry,
then integrate over the whole old table before taking any ratio. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal

open NonGaussian Budget NonGaussian.Height NonGaussian.Height.Wave MeasureTheory
open NonGaussian.Height.Experiment (old_order parent cell law past past_eq)
open NonGaussian.Bridge (ordinary Entered row)
open Scaling.Thermal Scaling.Thermal.Length
open scoped ENNReal

variable {X : ℕ → ℝ} {η K A δ r c : ℝ} {k₀ k J N M m l H i : ℕ}
    {s : Segment} {L T : List Segment} {F : Space → ℝ}
    {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {a : I}
    {loc : I → Site} {P : Site → I} {Y : Finset I} {Z : Finset Site} {β : Band}

theorem stage (hL : Admissible X η k₀ k J N (L ++ s::T))
    (hF : Continuous F) (hk₀ : 0 < k₀) (hk : 0 < k) (hs : s.long = false)
    (hr : 0 ≤ r) (hK : 8 ≤ K) (hq : 0 ≤ q)
    (ha : ∀ x ∈ Y, ¬parent loc K s x a)
    (h : ∀ ω : Experiment.Table, ∀ x ∈ Y, ∀ j u, Entered g q (parent loc K s x) j u →
      row g u j (cell loc s Y x)
        (Displace.chance loc K A (1/(M:ℝ)^2) (reserve r s) s (Surface.level F ω δ M k L)) ≤
        ENNReal.ofReal Displace.discount * row g u j (cell loc s Y x) 1) :
    let D := Surface.events F loc K A δ M k (L ++ s::T)
    Height.total law Y (ordinary g q a) (Height.weight r (L ++ [s]) D) ≤
      ENNReal.ofReal Displace.discount * Height.total law Y (ordinary g q a) (Height.weight r L D) := by
  intro D
  let V := fun b w (ω : Experiment.Table) => Height.weight r L D b w ω *
    Displace.chance loc K A (1/(M:ℝ)^2) (reserve r s) s (Surface.level F ω δ M k L) b w
  have he : Height.total law Y (ordinary g q a) (Height.weight r (L ++ [s]) D) =
      Height.total law Y (ordinary g q a) V := by
    refine Finset.sum_congr rfl fun b _ => tsum_congr fun w => ?_
    exact congrArg (· * ordinary g q a b w) (update_integral hL hF hk₀ hk hs hr).2
  have hm (b) (_ : b ∈ Y) (w) : Measurable (V b w) :=
    (update_integral hL hF hk₀ hk hs hr).1
  have hw (b) (_ : b ∈ Y) (w) : Measurable (Height.weight r L D b w) :=
    measurable_weight fun _ _ => Surface.measurable_events_of_continuous hF ..
  have hv := ((hL.valid s (by simp)).lt hk₀ hk).le
  rw [he,total_eq_lintegral hm,total_eq_lintegral hw,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω => over_cells (r := r) (A := A) hq hK
    (old_order hL hk₀ hk) ha (fun _ _ _ _ hp => chance_drop hK hv hp) (h ω)
    (Surface.value F δ M k (L ++ s::T)) (Surface.slope F δ M k (L ++ s::T)) ω

theorem at_index (hL : Admissible X η k₀ k J N L)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hi : i < L.length) (hs : L[i].long = false)
    (hF : Continuous F) (hr : 0 ≤ r) (hK : 8 ≤ K) (hq : 0 ≤ q)
    (hf : ∀ ω : Experiment.Table, Variation (Surface.level F ω δ M k (past L L[i])) L[i].v
      ((1/(M:ℝ)^2)/10000))
    (hv : reserve r L[i] ≤ 1/2)
    (ha : ∀ x ∈ Y, ¬parent loc K L[i] x a)
    (hw : Displace.Window c H K A (1/(M:ℝ)^2) m l)
    (hp : ∀ x ∈ Y, ∀ j u, Entered g q (parent loc K L[i] x) j u →
      Displace.Intact g u loc P (cell loc L[i] Y x) β Z (loc x) K H L[i].v)
    (ht : ∃ D : List (ℕ × ℕ), Displace.separated D ∧ m ≤ D.length ∧
      ∀ z ∈ D, L[i].u ≤ z.2 ∧ z.2+l ≤ z.1 ∧ z.1 ≤ L[i].v ∧ Remote.Inner β c (2^z.1)) :
    let B := Height.mass law Y (ordinary g q a) r L (Surface.events F loc K A δ M k L)
    B (i+1) ≤ ENNReal.ofReal Displace.discount * B i := by
  have he : L.take i ++ L[i] :: L.drop (i+1) = L := by
    rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have hl : Admissible X η k₀ k J N (L.take i ++ L[i] :: L.drop (i+1)) := by
    rw [he]; exact hL
  have he' := past_eq hl hk₀ hk
  rw [he] at he'
  simp only [he'] at hf
  obtain ⟨D,hD,hm,hp'⟩ := ht
  have h := stage (A := A) (M := M) (δ := δ) hl hF hk₀ hk hs hr hK hq ha
    (fun ω x hx j u hu => hw.apply (s := L[i]) (hp x hx j u hu) (hf ω)
      ⟨(reserve_pos r L[i]).le,hv⟩ hD hm hp' j)
  dsimp only at h
  rw [he,List.take_append_getElem hi] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal
