module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Output
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Denominator

/-! One exchange of large-charge/tensorhardy.md, 从标签交换到逐腿权, with explicit constants.
The weight of the outputs is that of the inputs, and the mean of the auxiliary dipoles
is removed by its lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n c : ℕ} {K L : ℝ} {s : Finset (I ⊕ O)}
  {T U : Multiset (Leg I O)} {i j : I} {J : Finset I} {g : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ}

/-- The constant of one exchange for tables of at most `c` legs. -/
def turn (c : ℕ) (K : ℝ) : ℝ := (2*K)^c * (K*(c+1))

omit [DecidableEq O] in
theorem dipole_table (hi : i ∉ J) :
    (insert i J).val.map (posi (O := O) fun k => decide (k = i)) = fix i::ₘJ.val.map aux ∧
    (insert i J).val.map (nega (O := O) fun k => decide (k = i)) = J.val.map fix+{aux i} := by
  have hJ (k) (hk : k ∈ J.val) : k ≠ i := fun e => hi (e ▸ hk)
  rw [Finset.insert_val_of_notMem hi,Multiset.map_cons,Multiset.map_cons]
  constructor
  · congr 1
    · simp [posi]
    · exact Multiset.map_congr rfl fun k hk => by simp [posi,hJ k hk]
  · rw [add_comm,Multiset.singleton_add]
    congr 1
    · simp [nega]
    · exact Multiset.map_congr rfl fun k hk => by simp [nega,hJ k hk]

/-- The cost comparison for all exchanges: the auxiliary dipoles pay for the changes. -/
theorem Move.cost (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hg : Good g) (st : Stage i J T U)
    {T' U' P' Q' : Multiset (Leg I O)} (m : Move i J T U T' U' P' Q')
    (hs : Within s (fix i::ₘfix i::ₘT+(J.val.map fix+U))) :
    weight g A D B w s (T'+U') * weight assisted A D B w s (P'+Q') ≤
      weight g A D B w s (fix i::ₘfix i::ₘT+(J.val.map fix+U)) * ∏ k ∈ insert i J, A k := by
  have hi : i ∉ J := by rcases st.local i with h | h | h <;> tauto
  obtain ⟨h₁,h₂⟩ := dipole_table (O := O) hi
  rw [← weight_dipole (s := s) (D := D) (B := B) (w := w) (fun k => (h.pos k).1.le)
    (fun k => decide (k = i)) (insert i J) (fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hs (fix k) (by simp)
      · exact hs (fix k) (by simp [hk])),h₁,h₂]
  exact weight_exchange h hL hg (m.shift st) m.free

/-- One exchange, where both outputs are already estimated. -/
theorem step (h : Weighted F A D B w n K L) (hL : 1 ≤ L) (hK : 1 ≤ K) (hN : need c K ≤ L)
    (hc : 4*c ≤ n) (hg : Good g) (st : Stage i J T U)
    (hs : Within s (fix i::ₘfix i::ₘT+(J.val.map fix+U)))
    (hT : (fix i::ₘfix i::ₘT+(J.val.map fix+U)).card ≤ c) {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hm : ∀ T' U' P' Q', Move i J T U T' U' P' Q' →
      F T' U' ≤ C * weight g A D B w s (T'+U') ∧
      F P' Q' ≤ E * weight assisted A D B w s (P'+Q')) :
    F (fix i::ₘfix i::ₘT) (J.val.map fix+U) ≤
      turn c K * (C*E) * weight g A D B w s (fix i::ₘfix i::ₘT+(J.val.map fix+U)) := by
  have hi : i ∉ J := by rcases st.local i with h | h | h <;> tauto
  have hJ := st.card_le
  have hV := weight_nonneg (s := s) h hL hg (fix i::ₘfix i::ₘT+(J.val.map fix+U))
  simp only [Multiset.card_add,Multiset.card_cons,Multiset.card_map,Finset.card_val] at hT
  have hW : 0 < ∏ k ∈ insert i J, A k := Finset.prod_pos fun k _ => (h.pos k).1
  have he := h.exchange {fix i} (J.val.map fix) (fix i::ₘT) U (J.val.map aux) {aux i} (by
    simp only [Multiset.card_add,Multiset.card_cons,Multiset.card_map,Finset.card_val,
      Multiset.card_singleton]
    omega) (by simp) (fix i) (Multiset.mem_cons_self _ _)
  have hd := denominator (s := s) h hK hL hN hc (fun k => decide (k = i)) (insert i J)
    (fun k hk => by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hs (fix k) (by simp)
      · exact hs (fix k) (by simp [hk]))
    ((Finset.card_insert_le _ _).trans (by omega))
  obtain ⟨h₁,h₂⟩ := dipole_table (O := O) hi
  rw [h₁,h₂] at hd
  simp only [Multiset.singleton_add,Multiset.erase_cons_head] at he
  set V := weight g A D B w s (fix i::ₘfix i::ₘT+(J.val.map fix+U))
  set W := ∏ k ∈ insert i J, A k
  have hb {T' U' P' Q' : Multiset (Leg I O)} (m : Move i J T U T' U' P' Q') :
      F T' U' * F P' Q' ≤ C*E*(V*W) := by
    obtain ⟨e₁,e₂⟩ := hm _ _ _ _ m
    calc _ ≤ (C * weight g A D B w s (T'+U')) * (E * weight assisted A D B w s (P'+Q')) :=
          mul_le_mul e₁ e₂ (h.nonneg _ _) (mul_nonneg hC (weight_nonneg h hL hg _))
      _ = C*E*(weight g A D B w s (T'+U') * weight assisted A D B w s (P'+Q')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (m.cost h hL hg st hs) (by positivity)
  have hs₁ := sum_le U _ fun y hy => hb (.take y hy)
  have hs₂ := sum_le (J.val.map (aux (O := O))) (fun y => F (fix i::ₘy::ₘT) (J.val.map fix+U) *
      F (fix i::ₘfix i::ₘ(J.val.map aux).erase y) (J.val.map fix+{aux i})) (c := C*E*(V*W))
    fun y hy => by
      obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hy
      exact hb (.back j hj)
  rw [Multiset.card_map,Finset.card_val] at hs₂
  have hF := h.nonneg (fix i::ₘfix i::ₘT) (J.val.map fix+U)
  have hG := h.nonneg (fix i::ₘJ.val.map aux) (J.val.map fix+{aux i})
  have hn : (U.card:ℝ)+J.card ≤ c+1 := by exact_mod_cast (by omega : U.card+J.card ≤ c+1)
  have hp : (2*K)^(insert i J).card ≤ (2*K)^c :=
    pow_le_pow_right₀ (by linarith) ((Finset.card_insert_le _ _).trans (by omega))
  refine le_of_mul_le_mul_right ?_ hW
  calc F (fix i::ₘfix i::ₘT) (J.val.map fix+U) * W
      ≤ F (fix i::ₘfix i::ₘT) (J.val.map fix+U) *
          ((2*K)^c * F (fix i::ₘJ.val.map aux) (J.val.map fix+{aux i})) :=
        mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right hp hG)) hF
    _ = (2*K)^c * (F (fix i::ₘfix i::ₘT) (J.val.map fix+U) *
          F (fix i::ₘJ.val.map aux) (J.val.map fix+{aux i})) := by ring
    _ ≤ (2*K)^c * (K * (U.card*(C*E*(V*W)) + J.card*(C*E*(V*W)))) :=
        mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂)
          (by linarith))) (by positivity)
    _ = (2*K)^c * (K * ((U.card+J.card)*(C*E*(V*W)))) := by ring
    _ ≤ (2*K)^c * (K * ((c+1)*(C*E*(V*W)))) := by gcongr
    _ = _ := by unfold turn; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
