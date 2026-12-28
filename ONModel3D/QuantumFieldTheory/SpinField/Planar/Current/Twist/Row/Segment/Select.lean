module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Block
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Selection

/-! A finite selection at exact records. Looking backwards from the
last record, keep an entire window at an eligible end and skip a
single step at an exception. Half of the increment pays both the
growth above the tilted line and a fixed charge per selected window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment

open NonGaussian Budget
open scoped Classical
open IntegerCharge.Growth.History (count sum_count)

variable {x : ℕ → ℝ} {C α τ A : ℝ} {m n a k k₀ J I : ℕ} {E : Set ℕ}
    {L : List Budget.Segment}

theorem count_inside (E : Set ℕ) {i j : ℕ} (h₁ : i ≤ m) (h₂ : n ≤ j) :
    count E m n ≤ count E i j := by
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨h,hv⟩ := Finset.mem_filter.mp hv
  obtain ⟨hm,hn⟩ := Finset.mem_Ico.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h₁.trans hm,hn.trans_le h₂⟩,hv⟩

private theorem charge (hg : Growth x C) (hk : C/2 + A ≤ (α-τ)*k)
    {u v : ℕ} (he : u+k = v) :
    x v - x u - (1+α) * ((v:ℝ)-u) + A ≤
      Budget.Segment.cost x 0 τ ⟨u,v,true⟩ := by
  have h : (u:ℝ)+k = v := by exact_mod_cast he
  have hd : (v:ℝ)-u = k := by linarith only [h]
  have hx := hg (show u ≤ v by omega)
  simp only [Budget.Segment.cost,↓reduceIte,hd]
  linarith only [hk,hx,h]

theorem select (hg : Growth x C) (hα : 0 < α) (hk : 0 < k)
    (hpay : C/2 + A ≤ (α-τ)*k) (hm : IsRecord x (1+α) m) (hmn : m ≤ n)
    (E : Set ℕ) (a k₀ J : ℕ) :
    ∃ L : List Budget.Segment, Admissible x α k₀ k J n L ∧
      (∀ s ∈ L, s.long = true ∧ m+a ≤ s.u ∧ s.v ∉ E) ∧
      x n - x m - (1+α)*((n:ℝ)-m) + A * L.length ≤
        totalCost x 0 τ L + (2+C) * ((a:ℝ)+k+count E m (n+1)) := by
  have hC := hg.nonneg
  have hp : 0 ≤ 2+C := by positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨v,hmv,hvn,hv,hgap⟩ := hm.select hmn
    by_cases h : m+a+k ≤ v
    · by_cases hb : v ∈ E
      · have hv' : v-1+1 = v := by omega
        obtain ⟨L,hL,he,hcost⟩ := ih (v-1) (by omega) (by omega)
        refine ⟨L,hL.mono (by omega),he,?_⟩
        have hstep := hg.linear (show v-1 ≤ v by omega)
        have ht : (↑(v-1 : ℕ):ℝ) + 1 = v := by exact_mod_cast hv'
        have hlow : count E m v + 1 ≤ count E m (n+1) := by
          have he' : count E v (v+1) = 1 := by
            rw [count,Nat.Ico_succ_singleton,Finset.filter_eq_self.mpr
              (fun _ hi => Finset.mem_singleton.mp hi ▸ hb),Finset.card_singleton]
          rw [← he',sum_count E hmv (by omega)]
          exact count_inside E le_rfl (by omega)
        have hc : (count E m v : ℝ)+1 ≤ count E m (n+1) := by exact_mod_cast hlow
        rw [hv',show (↑(v-1:ℕ):ℝ) = v-1 by linarith only [ht]] at hcost
        rw [show (↑(v-1:ℕ):ℝ) = v-1 by linarith only [ht]] at hstep
        linarith only [hcost,hstep,hgap,hα,mul_le_mul_of_nonneg_left hc hp]
      let u := v-k
      have hu : u+k = v := by unfold u; omega
      obtain ⟨L,hL,he,hcost⟩ := ih u (by omega) (by omega)
      refine ⟨⟨u,v,true⟩ :: L,(Budget.long_cons hL hu hv).mono hvn,?_,?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl|ht
        · exact ⟨rfl,by dsimp only; omega,hb⟩
        exact he _ ht
      rw [totalCost_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have hle : (count E m (u+1):ℝ) ≤ count E m (n+1) :=
        Nat.cast_le.mpr (count_inside E le_rfl (by omega))
      linarith only [hcost,hgap,charge hg hpay hu,mul_le_mul_of_nonneg_left hle hp]
    refine ⟨[],admissible_nil,by simp,?_⟩
    have hlen : (v:ℝ)-m ≤ (a:ℝ)+k+count E m (n+1) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (show v ≤ a+k+count E m (n+1)+m by omega)
    have ht := mul_nonneg (show 0 ≤ 1+α by positivity)
      (sub_nonneg.mpr (Nat.cast_le.mpr hmv : (m:ℝ) ≤ v))
    simp only [List.length_nil,Nat.cast_zero,mul_zero,add_zero,totalCost,List.map_nil,
      List.sum_nil,zero_add]
    linarith only [hg.linear hmv,hgap,ht,mul_le_mul_of_nonneg_left hlen hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment
