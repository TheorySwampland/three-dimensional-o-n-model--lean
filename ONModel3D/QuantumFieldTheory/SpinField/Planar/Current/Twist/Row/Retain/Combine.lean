module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Horizon

/-! One common period threshold supplies every panel of the finite
schedule. The early cut used in the loss estimate has the same
terminal window as the chosen interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open NonGaussian Budget MeasureTheory Filter Height Bridge
open Height.Wave hiding Table
open Height.Experiment
open Long (delay markCost)
open Long.Stage (Guard Closes envelope)
open Long.Layer (Fast)
open Long.Margin (bulk)
open Bridge.Prediction (region)
open Stage (allowance slice)
open scoped ENNReal

open StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian.Threshold (free_at_chi)
open Region (position place)
open scoped Classical

local notation "ν" => XY.freeState betaChi

variable {α τ K δ σ γ : ℝ} {W : ℕ → Prop} {r : Arrival.Demand} {k₀ k J N s t : ℕ}
    {d A C ξ ε ρ θ V c U R : ℝ} {u j ℓ M B : ℕ}

theorem estimate_on (hw : Record.Prepared ν α W)
    (hα : 0 ≤ α) (hτ' : τ < 1) (hγ : 1-τ/2 < γ)
    (hprice : ∃ (D : ℝ) (b : ℕ), 0 < D ∧ ∀ d > b,
      ∀ᶠ v : ℕ in atTop, W v → Height.Local.outerRecord ν v → Margin.Estimate ν ρ γ D d v)
    (hV : 0 ≤ V) (hA : 0 < A) (hξ : 0 ≤ ξ)
    (hB : 1 ≤ B) (hM : 16 ≤ M) (hK : (M:ℝ)+2 ≤ K)
    (hg : Growth (dyadicLog (boxSum ν)) C)
    (hd : 0 < d) (hm : ∀ᶠ v in atTop, Height.Local.outerRecord ν v → Mean ν d v)
    (hσ : 0 ≤ σ) (hU : 0 ≤ U) (hR : 0 < R)
    (hs : Arrival.SurvivalOn ν α ρ ξ M r V c A W)
    (ha : ∀ v : ℕ, ∀ᶠ P : Side in atTop, Stage.Access P M B v σ R r)
    (h : Guard K δ c k₀ k J B u (delay ξ k))
    (hc : Closes (boxSum ν) (envelope (2*A/d) d C)
      (Long.Stage.factor K δ R σ V U u) ξ ε τ k)
    (hf : ∀ᶠ v : ℕ in atTop, W v → Fast ν σ U ε k v) :
    Estimate W α τ K δ k₀ k J := by
  obtain ⟨θ,hθ,hgood⟩ := hs.range free_at_chi k
  obtain ⟨m,Q,hrec⟩ := Stage.periodic_recovery_of_estimate h.short h.long
    (show 0 ≤ 1-τ/2 by linarith only [hτ']) hγ hd
    (show 0 < allowance A d θ C k by unfold allowance; positivity) hprice
  obtain ⟨n,hn⟩ := exists_nat_ge (K+1)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hm.and (hgood.and hf))
  let H := max (max n M) (2^(m*max k₀ k))
  have h₁ : n ≤ H := (le_max_left n M).trans (le_max_left ..)
  have h₂ : M ≤ H := (le_max_right n M).trans (le_max_left ..)
  have h₃ : 2^(m*max k₀ k) ≤ H := le_max_right ..
  have hK' : 17 ≤ K := by
    have hm' : (16:ℝ) ≤ M := by exact_mod_cast hM
    linarith only [hm',hK]
  refine ⟨m,max Q (max L (u+k)),H,?_⟩
  intro N s t l hLayout hℒ hsel hspace
  have room {b v : ℕ} (hb : b ≤ H) (hv : v ≤ N) : b*2^v ≤ s :=
    (Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) hv)).trans hspace
  filter_upwards [hrec N,(eventually_all_finset (Finset.range (N+1))).mpr
    (fun v _ => ha v)] with P hrec' ha' hp o x q hq hx b i hi hmi
  let z : Schedule (Cube P) (Susceptibility.Torus.Edge P) :=
    ⟨Region.graph P,q,x,window o s N b,position o,K,δ,τ,k₀,k,J,N,dyadicLog (boxSum ν),α,l,
      Surface.chart s b,hq.1,h.large,h.positive,h.short,h.long,h.small,hℒ,hLayout.variation b⟩
  have valid (j : ℕ) (hj : j < l.length) := hℒ.bounded l[j] (List.getElem_mem hj)
  have access (j : ℕ) (hj : j < l.length) :
      Stage.Access P M B (z.stage j hj).s.v σ R r :=
    ha' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (valid j hj)))
  have intact (j : ℕ) (hj : j < l.length) : (z.stage j hj).Intact o s :=
    Stage.Intact.of_ball (z := z.stage j hj) (o := o) rfl (window_inside (N := N) (b := b) hp) hq hp le_rfl
  have hfull (j : ℕ) (hj : j < l.length) : (z.stage j hj).Full d := by
    obtain ⟨_,hW,hv⟩ := hsel l[j] (List.getElem_mem hj)
    have hm' : Mean ν d l[j].v := (hL _ (show L ≤ l[j].v by omega)).1 ((hw.selected _ hW).weak hα)
    refine Stage.full (z := z.stage j hj) hm' hd (fun y hy r hr => ?_)
      (Stage.targets_card (z := z.stage j hj) (o := o) (b := b) hp (valid j hj) rfl rfl)
    exact Stage.Access.panel (z := z.stage j hj) (access j hj) rfl ((intact j hj).mono (room h₂ (valid j hj))) hM
      (by change (M:ℝ)+1 ≤ K; linarith only [hK]) hq.2.1 hy hr
  obtain ⟨hl,hW,hv⟩ := hsel l[i] (List.getElem_mem hi)
  have hi' : i-m < l.length := by omega
  have huv : u+k ≤ l[i].v := by omega
  obtain ⟨hgd,hft⟩ := (hL _ (show L ≤ l[i].v by omega)).2
  have hloss : (z.stage i hi).Recovered ν ρ (allowance A d θ C k) :=
    hrec' (z.stage i hi) rfl hq.2.1 rfl hK' hα hℒ i hi hmi (by omega) hW
      (z.valid hi) (z.valid hi') (hfull _ hi') o ((intact i hi).mono (room h₃ (valid i hi)))
  have hsep : (z.stage i hi).Separated M := by
    refine Stage.Separated.of_ball (z := z.stage i hi) (b := b) (N := N) (o := o) hp rfl rfl rfl hx hK ?_
    change (K+1)*(2:ℝ)^l[i].v ≤ s
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans
      (by exact_mod_cast room h₁ (valid i hi))
  have hInt : z.Interior (place o) hi ν σ R B M r :=
    fun y hy a u hu ho =>
      Stage.Access.interior (z := z.stage i hi) (access i hi) rfl ((intact i hi).mono (room h₂ (valid i hi)))
        (by change (M:ℝ)+1 ≤ K; linarith only [hK]) hq.2.1 hy hu ho
        (z.layer i hi y) rfl rfl
  exact z.step (place o) hi free_at_chi hg hξ hA hd hθ hV hU hσ hR hM hB h hc
    (hft hW) (hgd hW) hsep (hfull _ hi) hloss hInt hl huv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
