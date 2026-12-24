module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Miss
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Last

/-! The limit of one mark between two local windows, and the mean square of the time around the terminal site in terms of its first two moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge (pairResponse pairResponse_nonneg)
open Bridge.Chain.Marks (lag measurable_lag)
open Height.Wave (Space)
open State (Window)
open scoped Topology ENNReal
variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G κ f φ h Ψ : Space → ℝ} {α ρ : ℝ}


/-- The reading with one mark as an average of the local marks. -/
theorem read_mark (N : Medium) (hκ : ∀ x, 0 ≤ κ x) (hφ : ∀ x, 0 ≤ φ x) (hf : ∀ x, 0 ≤ f x) :
    N.read (N.spot κ) [φ] f = ENNReal.ofReal ((∑ y, φ (N.place y)*N.two κ f N.q y)/N.volume) := by
  have hV := N.volume_pos
  have hU := N.unit_pos
  have hT := N.time_pos
  have h := load_append N.graph (σ := N.spot κ) (τ := N.raw f) N.nonneg [] (N.mark φ)
  change load N.graph (N.spot κ) ([]++[N.mark φ]) (N.raw f) N.q = _
  rw [h,mass_nil]
  have p (a b y : N.I) : 0 ≤ pairResponse N.graph N.q a b y/2 := div_nonneg (pairResponse_nonneg _ N.nonneg ..) zero_le_two
  have e (a : N.I) : N.spot κ a*∑ y, N.mark φ y*beat N.graph (N.raw f) a y N.q =
      ∑ y, ∑ b, ENNReal.ofReal (κ (N.place a)/(N.volume^2*N.unit)*(φ (N.place y)/(N.volume*N.time)*(f (N.place b)*(pairResponse N.graph N.q a b y/2)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [beat,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ENNReal.ofReal_mul (div_nonneg (hκ _) (by positivity)),ENNReal.ofReal_mul (div_nonneg (hφ _) (by positivity)),ENNReal.ofReal_mul (hf _)]
    rfl
  have p' (a y b : N.I) : 0 ≤ κ (N.place a)/(N.volume^2*N.unit)*(φ (N.place y)/(N.volume*N.time)*(f (N.place b)*(pairResponse N.graph N.q a b y/2))) :=
    mul_nonneg (div_nonneg (hκ _) (by positivity)) (mul_nonneg (div_nonneg (hφ _) (by positivity)) (mul_nonneg (hf _) (p a b y)))
  simp only [e]
  have e₂ : ∑ a, ∑ y, ∑ b, ENNReal.ofReal (κ (N.place a)/(N.volume^2*N.unit)*(φ (N.place y)/(N.volume*N.time)*(f (N.place b)*(pairResponse N.graph N.q a b y/2)))) =
      ENNReal.ofReal (∑ a, ∑ y, ∑ b, κ (N.place a)/(N.volume^2*N.unit)*(φ (N.place y)/(N.volume*N.time)*(f (N.place b)*(pairResponse N.graph N.q a b y/2)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun b _ => p' a y b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun b _ => p' a y b]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => p' a y b]
  rw [e₂]
  congr 1
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Medium.two,cross]
  simp only [Function.comp_apply,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  field_simp

/-- The limit of one mark between two local windows. -/
theorem flat_mark (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Window κ ρ) (hφ : Window φ ρ) (hf : Window f ρ) :
    Tendsto (fun i => (M i).read ((M i).spot κ) [φ] f) 𝒰 (𝓝 (ENNReal.ofReal (∫ x, φ x*(α*pot G κ x*pot G f x)))) := by
  simp only [fun i => read_mark (M i) hκ.nonneg hφ.nonneg hf.nonneg]
  refine ENNReal.tendsto_ofReal ?_
  have cκ := hG.pot_continuous hκ.continuous (Order.Window.compact hκ)
  have cf := hG.pot_continuous hf.continuous (Order.Window.compact hf)
  have hw : Window (fun x => φ x*(α*pot G κ x*pot G f x)) ρ := Order.Window.mul hφ ((continuous_const.mul cκ).mul cf)
    fun x => mul_nonneg (mul_nonneg hα (hG.pot_nonneg hκ.nonneg x)) (hG.pot_nonneg hf.nonneg x)
  refine (hM.riemann _ hw).congr_dist ?_
  obtain ⟨B,hB,hb⟩ := Order.Window.bounded hφ
  have hd := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hM.flat κ f hκ hf)
  have hd' := hd.const_mul B
  rw [ENNReal.toReal_zero,mul_zero] at hd'
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hd'
  have hV := (M i).volume_pos
  have hr : ((M i).drift G α ρ κ f (M i).q).toReal = ∑ y ∈ (M i).within ρ, (M i).slip G α κ f (M i).q y/(M i).volume := by
    rw [Medium.drift,ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun y _ => ENNReal.toReal_ofReal (div_nonneg ((M i).slip_nonneg ..) hV.le)
  rw [Function.comp_apply,hr,Real.dist_eq,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hV,← Finset.sum_div,mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hV.le
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hz (y : (M i).I) (hy : y ∉ (M i).within ρ) : |φ ((M i).place y)*(α*pot G κ ((M i).place y)*pot G f ((M i).place y))-
      φ ((M i).place y)*(M i).two κ f (M i).q y| = 0 := by
    rw [hφ.outside _ (not_le.mp fun h => hy ((M i).mem_within.mpr h)),zero_mul,zero_mul,sub_zero,abs_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ((M i).within ρ)) fun y _ hy => hz y hy]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hφ.nonneg _),abs_sub_comm]
  exact mul_le_mul (hb _) (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) hB.le

/-- The potential is symmetric between two windows. -/
theorem pot_adjoint [𝒰.NeBot] (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hκ : Window κ ρ) (hf : Window f ρ) :
    ∫ x, κ x*pot G f x = ∫ x, f x*pot G κ x := by
  have h₁ := hM.plain hG hκ hf
  have h₂ := hM.plain hG hf hκ
  have e (i : ι) : (M i).read ((M i).spot κ) [] f = (M i).read ((M i).spot f) [] κ := read_flip ..
  simp only [e] at h₁
  have h := tendsto_nhds_unique h₁ h₂
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => mul_nonneg (hκ.nonneg x) (hG.pot_nonneg hf.nonneg x))
    (integral_nonneg fun x => mul_nonneg (hf.nonneg x) (hG.pot_nonneg hκ.nonneg x))).mp h

/-- Two marks around the actual terminal site. -/
def twice (N : Medium) (σ : N.I → ℝ≥0∞) (Ψ h : Space → ℝ) : ℝ≥0∞ :=
  ∑ b, N.raw h b*load N.graph σ [N.tag Ψ b,N.tag Ψ b] (Pi.single b 1) N.q

theorem one_order {K : Type*} (a : K) (F : List K → ℝ≥0∞) : ([a].permutations.map F).sum = F [a] := by
  rw [((List.permutations_perm_permutations' [a]).map F).sum_eq]
  simp [List.permutations',List.permutations'Aux]

theorem gap_square {T a : ℝ≥0∞} (hT : T ≠ ⊤) (ha : a ≠ ⊤) : gap T a*gap T a+2*a*T = T*T+a*a := by
  rcases le_total T a with h | h
  · obtain ⟨c,rfl⟩ := exists_add_of_le h
    rw [gap,tsub_eq_zero_of_le h,ENNReal.add_sub_cancel_left hT,zero_add]
    ring
  · obtain ⟨c,rfl⟩ := exists_add_of_le h
    rw [gap,tsub_eq_zero_of_le h,ENNReal.add_sub_cancel_left ha,add_zero]
    ring

/-- The mean square in terms of the first two moments. -/
theorem spread_moment (N : Medium) (σ : N.I → ℝ≥0∞) (Ψ h : Space → ℝ) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    N.spread σ Ψ h a+2*a*N.pin σ [] Ψ [] h = 2*twice N σ Ψ h+a*a*N.read σ [] h := by
  have hq := N.nonneg
  have hm (b : N.I) : Measurable (N.watch Ψ b) := N.measurable_watch Ψ b
  have hfin (b : N.I) (r : N.I → ℝ) : N.watch Ψ b r ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hg (b : N.I) : Measurable fun r => gap (N.watch Ψ b r) a := measurable_gap (hm b) a
  have key (b : N.I) : final N.graph σ [] (Pi.single b 1) (fun r => gap (N.watch Ψ b r) a*gap (N.watch Ψ b r) a) N.q+
      2*a*load N.graph σ [N.tag Ψ b] (Pi.single b 1) N.q =
        2*load N.graph σ [N.tag Ψ b,N.tag Ψ b] (Pi.single b 1) N.q+a*a*load N.graph σ [] (Pi.single b 1) N.q := by
    have h₁ : load N.graph σ [N.tag Ψ b] (Pi.single b 1) N.q = final N.graph σ [] (Pi.single b 1) (N.watch Ψ b) N.q := by
      have h := final_total N.graph (σ := σ) (τ := Pi.single b 1) hq [N.tag Ψ b]
      have e : tally [N.tag Ψ b] N.q = N.watch Ψ b := by
        funext r
        simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        rfl
      rw [e,one_order] at h
      exact h.symm
    have h₂ : 2*load N.graph σ [N.tag Ψ b,N.tag Ψ b] (Pi.single b 1) N.q =
        final N.graph σ [] (Pi.single b 1) (fun r => N.watch Ψ b r*N.watch Ψ b r) N.q := by
      have h := final_total N.graph (σ := σ) (τ := Pi.single b 1) hq [N.tag Ψ b,N.tag Ψ b]
      have e : tally [N.tag Ψ b,N.tag Ψ b] N.q = fun r => N.watch Ψ b r*N.watch Ψ b r := by
        funext r
        simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
        rfl
      rw [e,two_orders] at h
      rw [h,two_mul]
    have h₃ : load N.graph σ [] (Pi.single b 1) N.q = final N.graph σ [] (Pi.single b 1) (fun _ => 1) N.q := (final_one N.graph hq).symm
    rw [h₁,h₂,h₃,← final_scale N.graph (hm b),← final_scale N.graph (X := fun _ => 1) measurable_const,
      ← final_add N.graph (X := fun r => gap (N.watch Ψ b r) a*gap (N.watch Ψ b r) a) ((hg b).mul (hg b)) _,
      ← final_add N.graph (X := fun r => N.watch Ψ b r*N.watch Ψ b r) ((hm b).mul (hm b)) _]
    congr 1
    funext r
    rw [mul_one]
    exact gap_square (hfin b r) ha
  have e₀ : N.read σ [] h = ∑ b, N.raw h b*load N.graph σ [] (Pi.single b 1) N.q := by
    have h₁ := final_end N.graph (σ := σ) (q := N.q) (l := []) (X := fun _ => 1) measurable_const (N.raw h)
    simp only [final_one N.graph hq] at h₁
    exact h₁
  have e₁ : N.pin σ [] Ψ [] h = ∑ b, N.raw h b*load N.graph σ [N.tag Ψ b] (Pi.single b 1) N.q := rfl
  rw [e₀,e₁,twice,Medium.spread]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_left_comm (2*a),mul_left_comm 2,mul_left_comm (a*a),← mul_add,← mul_add,key]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
