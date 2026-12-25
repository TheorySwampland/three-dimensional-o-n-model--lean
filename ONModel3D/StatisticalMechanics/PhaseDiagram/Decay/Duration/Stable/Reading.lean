module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable.Affine
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle

/-! The multiaffine function of a table of labels with fixed signs on a finite
ferromagnetic graph, reconnect/exchange.md. A positive label is read by the factor
`1 + x z` and a negative one by `x + conj z`; up to a constant both are first order
factors in causal directions, hence the Rayleigh inequality holds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable

open Finset
open StatisticalMechanics.LeeYang (Axis mean)
open LayerBridge.Capacity (exchange continuous_exchange mean_add mean_const_mul)
open Product (table ray rays sheared slopes sheared_causal continuous_slopes tags_perm)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags continuous_tags)

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {L : Type} [DecidableEq L] {w : L → I → ℝ} {s : L → Bool}

theorem sheared_cons (i : Fin N) (p : ℝ × (Axis I N → ℝ)) (l : List (ℝ × (Axis I N → ℝ)))
    (k : List (Axis I N → ℝ)) :
    sheared (exchange u v J) i (p :: l) k =
      sheared (exchange u v J) i l k + p.1 * sheared (exchange u v J) i l (p.2 :: k) := by
  have hc (k) : Continuous fun σ : I → Spin N => (slopes i l σ * tags i k σ).re :=
    Complex.continuous_re.comp ((continuous_slopes i l).mul (continuous_tags i k))
  rw [sheared, sheared, sheared, ← mean_const_mul,
    ← mean_add _ (hc k) ((hc _).const_mul _)
      (continuous_exchange (u := u) (v := v) (J := J) N)]
  refine congrArg _ (funext fun σ => ?_)
  rw [← Complex.re_ofReal_mul, ← Complex.add_re]
  congr 1
  simp only [slopes, tags, List.map_cons, List.prod_cons]
  ring

theorem sheared_perm (i : Fin N) (l : List (ℝ × (Axis I N → ℝ))) {k k' : List (Axis I N → ℝ)}
    (h : k.Perm k') : sheared (exchange u v J) i l k = sheared (exchange u v J) i l k' := by
  rw [sheared, sheared, tags_perm i h]

/-- The first order factor of a label at the value `x`. -/
def slot (i j : Fin N) (w : L → I → ℝ) (s : L → Bool) (x : L → ℝ) (l : L) :
    ℝ × (Axis I N → ℝ) :=
  if s l = true then (x l, ray i j 1 (w l)) else (-(x l)⁻¹, ray i j (-1) (w l))

/-- The positive labels in `S` and the negative labels of `Q` outside `S`, with a background. -/
def part (u v : E → I) (J : E → ℝ) (i j : Fin N) (w : L → I → ℝ) (s : L → Bool)
    (D M : Multiset (I → ℝ)) (Q S : Finset L) : ℝ :=
  table u v J i j (D + (S.filter fun l => s l = true).val.map w)
    (M + ((Q \ S).filter fun l => s l = false).val.map w)

variable {D M : Multiset (I → ℝ)} {Q S : Finset L} {b : L}

omit [Fintype I] in
private theorem filter_add {p : L → Prop} [DecidablePred p] {S : Finset L} (hb : b ∉ S) (h : p b) :
    ((insert b S).filter p).val.map w = w b ::ₘ (S.filter p).val.map w := by
  rw [filter_insert, ite_eq_left h, insert_val_of_notMem fun h => hb (mem_filter.mp h).1,
    Multiset.map_cons]

omit [Fintype I] in
private theorem filter_skip {p : L → Prop} [DecidablePred p] {S : Finset L} (h : ¬p b) :
    ((insert b S).filter p).val.map w = (S.filter p).val.map w := by
  rw [filter_insert, ite_eq_right h]

theorem part_out_pos (hb : b ∉ S) (h : s b = true) :
    part u v J i j w s D M (insert b Q) S = part u v J i j w s D M Q S := by
  rw [part, part, insert_sdiff_of_notMem _ hb, filter_skip (by simp [h])]

theorem part_in_pos (hb : b ∉ S) (hQ : b ∉ Q) (h : s b = true) :
    part u v J i j w s D M (insert b Q) (insert b S) = part u v J i j w s (w b ::ₘ D) M Q S := by
  rw [part, part, filter_add hb h, insert_sdiff_insert, sdiff_insert_of_notMem hQ,
    Multiset.add_cons, Multiset.cons_add]

theorem part_out_neg (hb : b ∉ S) (hQ : b ∉ Q) (h : s b = false) :
    part u v J i j w s D M (insert b Q) S = part u v J i j w s D (w b ::ₘ M) Q S := by
  rw [part, part, insert_sdiff_of_notMem _ hb,
    filter_add (fun h => hQ (mem_sdiff.mp h).1) h, Multiset.add_cons, Multiset.cons_add]

theorem part_in_neg (hQ : b ∉ Q) (h : s b = false) :
    part u v J i j w s D M (insert b Q) (insert b S) = part u v J i j w s D M Q S := by
  rw [part, part, filter_skip (by simp [h]), insert_sdiff_insert, sdiff_insert_of_notMem hQ]

/-- The reading of the first order factors is the multiaffine function, up to a constant. -/
theorem sheared_slots (hij : i ≠ j) {x : L → ℝ} (hx : ∀ l, 0 < x l) {l : List L} (hl : l.Nodup)
    (P K : List (I → ℝ)) :
    (∏ b ∈ l.toFinset with s b = false, x b) *
        sheared (exchange u v J) i (l.map (slot i j w s x)) (rays i j P K) =
      (-1) ^ K.length *
        ∑ S ∈ l.toFinset.powerset, part u v J i j w s P K l.toFinset S * ∏ b ∈ S, x b := by
  induction l generalizing P K with
  | nil =>
    simp only [List.toFinset_nil, filter_empty, prod_empty, List.map_nil, one_mul, powerset_empty,
      sum_singleton, mul_one, part, sdiff_empty, empty_val, Multiset.map_zero, add_zero]
    rw [← Product.mean_tags hij]
    simp [sheared, slopes]
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hl
    have hb' : b ∉ l.toFinset := by simpa using hb
    have hS {S : Finset L} (hS : S ∈ l.toFinset.powerset) : b ∉ S :=
      fun h => hb' (mem_powerset.mp hS h)
    rw [List.map_cons, sheared_cons, List.toFinset_cons, sum_powerset_insert hb']
    by_cases h : s b = true
    · rw [filter_insert, ite_eq_right (by simp [h]), slot, ite_eq_left h, mul_add, ih hl P K,
        mul_left_comm]
      have h1 := ih hl (w b :: P) K
      rw [show rays i j (w b :: P) K = ray i j 1 (w b) :: rays i j P K from rfl] at h1
      rw [h1, mul_left_comm (x b), ← mul_add, mul_sum]
      congr 2
      · exact sum_congr rfl fun S h' => by rw [part_out_pos (hS h') h]
      · refine sum_congr rfl fun S h' => ?_
        rw [part_in_pos (hS h') hb' h, prod_insert (hS h')]
        change x b * (part u v J i j w s (w b ::ₘ (P : Multiset _)) K l.toFinset S * _) = _
        ring
    · have h : s b = false := by simpa using h
      rw [filter_insert, ite_eq_left h, prod_insert (by simpa using fun h => absurd h hb),
        slot, ite_eq_right (by simp [h]), mul_add]
      have h1 := ih hl P (w b :: K)
      have hp : (ray i j (-1) (w b) :: rays i j P K).Perm (rays i j P (w b :: K)) :=
        List.perm_middle.symm
      rw [← sheared_perm i _ hp, List.length_cons, pow_succ] at h1
      have h0 := ih hl P K
      have hc : x b * (x b)⁻¹ = 1 := mul_inv_cancel₀ (hx b).ne'
      have e1 : (∑ S ∈ l.toFinset.powerset, part u v J i j w s P K (insert b l.toFinset) S *
          ∏ b ∈ S, x b) = ∑ S ∈ l.toFinset.powerset,
            part u v J i j w s P (w b :: K : List _) l.toFinset S * ∏ b ∈ S, x b :=
        sum_congr rfl fun S h' => by rw [part_out_neg (hS h') hb' h]; rfl
      have e2 : (∑ S ∈ l.toFinset.powerset, part u v J i j w s P K (insert b l.toFinset)
          (insert b S) * ∏ b ∈ insert b S, x b) = x b * ∑ S ∈ l.toFinset.powerset,
            part u v J i j w s P K l.toFinset S * ∏ b ∈ S, x b := by
        rw [mul_sum]
        exact sum_congr rfl fun S h' => by rw [part_in_neg hb' h, prod_insert (hS h')]; ring
      rw [e1, e2]
      linear_combination x b * h0 - h1 - (∏ b ∈ l.toFinset with s b = false, x b) *
        sheared (exchange u v J) i (l.map (slot i j w s x))
          (ray i j (-1) (w b) :: rays i j P K) * hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Stable
end
