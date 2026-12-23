module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Blow
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Shortage

/-! The word of two legs of each sign is the sum of its two pairings in the scaling limit. A definite deficit at one configuration would persist on a macroscopic set of sites, against the vanishing planar deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel)
open Harmonic.Limit (value sample)
open Harmonic.Pair (profile)
open Harmonic.Spatial (point index)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
  {X : Fin 4 → Point 2}

/-- Two legs of each sign. -/
def fourLabels : Fin 4 → Label := ![.plus,.plus,.minus,.minus]

theorem four_kernel (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (w : Fin 4 → Site) :
    kernel ν R fourLabels w = crossed ν (w 0) (w 1) (w 2) (w 3)/axial ν R^2 := by
  have h₁ : Harmonic.value ν fourLabels w = crossed ν (w 0) (w 1) (w 2) (w 3) := by
    rw [Harmonic.value,Harmonic.product,Fin.prod_univ_four,crossed]
    change Dipole.corr ν (evaluation (w 0)*evaluation (w 1)*(evaluation (w 2))⁻¹*(evaluation (w 3))⁻¹) = _
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_inv]
    abel
  have h₂ : Harmonic.norm ν R fourLabels = axial ν R^2 := by
    rw [Harmonic.norm,Harmonic.scale,Fin.prod_univ_four]
    change Real.sqrt (axial ν R)*Real.sqrt (axial ν R)*Real.sqrt (axial ν R)*Real.sqrt (axial ν R) = _
    rw [Real.mul_self_sqrt (Threshold.axial_pos hν R).le,mul_assoc,Real.mul_self_sqrt (Threshold.axial_pos hν R).le]
    ring
  rw [kernel,h₁,h₂]

/-- The normalised pair of two of the four sites, along all configurations close to X. -/
theorem pair_diagonal (h : Harmonic.Limit.Joint ν η U v) {j k : Fin 4} (hjk : X j ≠ X k) :
    Tendsto (fun a : ι × (Fin 4 → Point 2) => twoPoint ν (index (v a.1) (a.2 j)-index (v a.1) (a.2 k))/axial ν (2^(v a.1)))
      ((U:Filter ι) ×ˢ 𝓝 X) (𝓝 (profile ν (U:Filter ι) v .magnetic (X j-X k))) := by
  let e : (Fin 4 → Point 2) → Fin 2 ⊕ Empty → Point 2 := fun Y => Sum.elim ![Y j,Y k] Empty.elim
  have he : Continuous e := continuous_pi fun s => by
    rcases s with s | s
    · fin_cases s
      exacts [continuous_apply j,continuous_apply k]
    · exact s.elim
  have hi : Function.Injective (e X) := by
    refine Sum.elim_injective.mpr ⟨fun s t hst => ?_,fun s => s.elim,fun _ s => s.elim⟩
    fin_cases s <;> fin_cases t
    · rfl
    · exact absurd hst hjk
    · exact absurd hst.symm hjk
    · rfl
  have h₁ := (h.diagonal pairLabel hi).comp (tendsto_id.prodMap (he.tendsto X))
  have h₂ : value ν (U:Filter ι) v pairLabel (e X) = profile ν (U:Filter ι) v .magnetic (X j-X k) :=
    pair_value h (X := ![X j,X k]) hjk Empty.elim
  rw [h₂] at h₁
  refine h₁.congr fun a => ?_
  change kernel ν (2^(v a.1)) pairLabel (index (v a.1) ∘ Sum.elim ![a.2 j,a.2 k] Empty.elim) = _
  rw [Sum.comp_elim,pair_kernel h.free]
  rfl

theorem four_diagonal (h : Harmonic.Limit.Joint ν η U v) (hX : Function.Injective X) :
    Tendsto (fun a : ι × (Fin 4 → Point 2) => crossed ν (index (v a.1) (a.2 0)) (index (v a.1) (a.2 1))
      (index (v a.1) (a.2 2)) (index (v a.1) (a.2 3))/axial ν (2^(v a.1))^2)
      ((U:Filter ι) ×ˢ 𝓝 X) (𝓝 (value ν (U:Filter ι) v fourLabels X)) :=
  (h.diagonal fourLabels hX).congr fun a => by
    change kernel ν (2^(v a.1)) fourLabels (index (v a.1) ∘ a.2) = _
    rw [four_kernel h.free]
    rfl

/-- The two pairings minus the word of two legs of each sign. -/
def shortfall (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (X : Fin 4 → Point 2) : ℝ :=
  profile ν (U:Filter ι) v .magnetic (X 0-X 2)*profile ν (U:Filter ι) v .magnetic (X 1-X 3) +
    profile ν (U:Filter ι) v .magnetic (X 0-X 3)*profile ν (U:Filter ι) v .magnetic (X 1-X 2) -
      value ν (U:Filter ι) v fourLabels X

theorem deficit_eq (hν : IsFreeBoundaryState betaChi ν) (o z x y : Site) : Bridge.deficit ν o z x y =
    twoPoint ν (o-x)*twoPoint ν (z-y)+twoPoint ν (o-y)*twoPoint ν (z-x)-crossed ν o z x y := by
  have e (a b : Site) : StatisticalMechanics.PhaseDiagram.spinTwoPoint ν (a-b) = twoPoint ν (b-a) := by
    rw [← neg_sub b a]
    exact twoPoint_neg hν _
  rw [Bridge.deficit,e,e,e,e]
  rfl

theorem deficit_nonneg' (hν : IsFreeBoundaryState betaChi ν) (o z x y : Site) : 0 ≤ Bridge.deficit ν o z x y := by
  rw [deficit_eq hν]
  linarith only [crossed_upper hν o z x y]

/-- A definite shortfall persists at all sites which are close to the given configuration. -/
theorem shortfall_near (h : Harmonic.Limit.Joint ν η U v) (hX : Function.Injective X) {c : ℝ} (hc : c < shortfall ν U v X) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in U, ∀ w : Fin 4 → Site, (∀ j, ‖point (v i) (w j)-X j‖ < ρ) →
      c*axial ν (2^(v i))^2 ≤ Bridge.deficit ν (w 0) (w 1) (w 2) (w 3) := by
  have hn {j k : Fin 4} (hjk : j ≠ k) : X j ≠ X k := fun he => hjk (hX he)
  have ht := (((pair_diagonal h (hn (j := 0) (k := 2) (by decide))).mul (pair_diagonal h (hn (j := 1) (k := 3) (by decide)))).add
    ((pair_diagonal h (hn (j := 0) (k := 3) (by decide))).mul (pair_diagonal h (hn (j := 1) (k := 2) (by decide))))).sub
      (four_diagonal h hX)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (ht.eventually (lt_mem_nhds hc))
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff.mp hQ
  refine ⟨ρ,hρ,hP.mono fun i hi w hw => ?_⟩
  have hY : Q fun j => point (v i) (w j) := hρ' ((dist_pi_lt_iff hρ).mpr fun j => by rw [dist_eq_norm]; exact hw j)
  have h₁ := hPQ hi hY
  simp only [index_point] at h₁
  have hA := Threshold.axial_pos h.free (2^(v i))
  rw [deficit_eq h.free]
  have h₂ := mul_le_mul_of_nonneg_right h₁.le (sq_nonneg (axial ν (2^(v i))))
  refine h₂.trans_eq ?_
  field_simp

/-- A ball of fixed size contains a fixed fraction of the sites of the scale. -/
theorem near_count (hv : Tendsto v U atTop) (x : Point 2) {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} (hL : ‖x‖+ρ ≤ L) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in U, κ*((2:ℝ)^(v i))^3 ≤
      ((((box (L*2^(v i))).filter fun w => ‖point (v i) w-x‖ < ρ).card : ℕ) : ℝ) := by
  classical
  obtain ⟨π,hπ⟩ := exists_peak x hρ
  have hs (Y : Point 2) (hY : π Y ≠ 0) : ‖Y‖ ≤ L := by
    have := norm_le_norm_add_norm_sub' Y x
    linarith only [this,hπ.near Y hY,hL]
  obtain ⟨M,hM⟩ := hπ.continuous.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) L)
    fun z hz => by_contra fun hn => hz (mem_closedBall_zero_iff.mpr (hs z hn)))
  have hM' (Y : Point 2) : π Y ≤ max M 1 := ((le_abs_self _).trans (hM Y)).trans (le_max_left _ _)
  have hp : (0:ℝ) < max M 1 := lt_max_of_lt_right one_pos
  have hB : Bump π (max M 1) L := ⟨hπ.nonneg,hM',hs⟩
  have ht := sum_limit hv hπ.continuous hB (Λ := fun i => box (L*2^(v i))) (.of_forall fun _ => Finset.Subset.refl _)
  rw [hπ.mass] at ht
  refine ⟨1/(2*max M 1),by positivity,(ht.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))).mono fun i hi => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hi
  have h₁ : (∑ w : ↥(box (L*2^(v i))), π (point (v i) w.val)) ≤
      max M 1*(((box (L*2^(v i))).filter fun w => ‖point (v i) w-x‖ < ρ).card:ℝ) := by
    rw [Finset.sum_coe_sort (box (L*2^(v i))) fun w => π (point (v i) w),
      ← Finset.sum_filter_of_ne (p := fun w => ‖point (v i) w-x‖ < ρ) fun w _ hw => hπ.near _ hw]
    refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => hM' _).trans_eq ?_
    rw [nsmul_eq_mul,mul_comm]
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith only [hi,h₁]

/-- The word of two legs of each sign is at least the sum of its pairings. -/
theorem shortfall_nonpos (W : World ν η U v) (hX : Function.Injective X) : shortfall ν U v X ≤ 0 := by
  classical
  by_contra! hn
  have hν := W.joint.free
  obtain ⟨F,hF,hW⟩ := W.normal
  obtain ⟨ρ,hρ,hnear⟩ := shortfall_near W.joint hX (half_lt_self hn)
  set c := shortfall ν U v X/2 with hc
  have hc₀ : 0 < c := half_pos hn
  obtain ⟨L,hL⟩ := exists_nat_ge (‖X‖+ρ)
  have hL' (j : Fin 4) : ‖X j‖+ρ ≤ L := (add_le_add_left (norm_le_pi_norm X j) ρ).trans hL
  have hL₀ : 0 < L := by
    have : (0:ℝ) < L := (add_pos_of_nonneg_of_pos (norm_nonneg X) hρ).trans_le hL
    exact_mod_cast this
  choose κ hκ hcount using fun j => near_count W.joint.grows (X j) hρ (hL' j)
  obtain ⟨C,hC,hbulk⟩ := bulk_le hν W.pos.le 0
  have hlim := (Charge.boxDeficit_mul hν hF hW hL₀).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp W.joint.grows)
  have hκ' : 0 < κ 0*κ 1*κ 2*κ 3*c/C^2 := by have := hκ 0; have := hκ 1; have := hκ 2; have := hκ 3; positivity
  obtain ⟨i,hi,hi₁,hi₂,hi₃,hi₄⟩ := ((hlim.eventually (gt_mem_nhds hκ')).and (hnear.and ((eventually_all.mpr hcount).and
    (W.joint.selected.and (W.joint.grows.eventually (eventually_ge_atTop 3)))))).exists
  set n := v i
  let T (j : Fin 4) : Finset Site := (box (L*2^n)).filter fun w => ‖point n w-X j‖ < ρ
  have hT (j : Fin 4) : T j ⊆ box (L*2^n) := Finset.filter_subset _ _
  have hA := Threshold.axial_pos hν (2^n)
  have mono {S S' : Finset Site} (hS : S ⊆ S') {f g : Site → ℝ} (hg : ∀ w, 0 ≤ g w) (hf : ∀ w ∈ S, f w ≤ g w) :
      ∑ w ∈ S, f w ≤ ∑ w ∈ S', g w :=
    (Finset.sum_le_sum hf).trans (Finset.sum_le_sum_of_subset_of_nonneg hS fun w _ _ => hg w)
  have hd := deficit_nonneg' hν
  have h₁ : ((T 0).card:ℝ)*(((T 1).card:ℝ)*(((T 2).card:ℝ)*(((T 3).card:ℝ)*(c*axial ν (2^n)^2)))) ≤
      ∑ o ∈ box (L*2^n), ∑ z ∈ box (L*2^n), ∑ x ∈ box (L*2^n), ∑ y ∈ box (L*2^n), Bridge.deficit ν o z x y := by
    simp only [← nsmul_eq_mul,← Finset.sum_const]
    refine mono (hT 0) (fun o => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hd ..)
      fun o ho => mono (hT 1) (fun z => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hd ..)
        fun z hz => mono (hT 2) (fun x => Finset.sum_nonneg fun y _ => hd ..) fun x hx => mono (hT 3) (fun y => hd ..)
          fun y hy => ?_
    refine hi₁ ![o,z,x,y] fun j => ?_
    fin_cases j
    exacts [(Finset.mem_filter.mp ho).2,(Finset.mem_filter.mp hz).2,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2]
  have h₂ := hbulk n hi₄ hi₃
  rw [add_zero,legUnit,mul_pow,Real.sq_sqrt hA.le] at h₂
  have hB : 0 < ((2^n:ℕ):ℝ)^3*boxSum ν (2^n) := Long.Margin.bulk_pos hν n
  simp only [Function.comp_apply] at hi
  rw [div_lt_iff₀ (pow_pos hB 2)] at hi
  have h₃ : (((2^n:ℕ):ℝ)^3*boxSum ν (2^n))^2 ≤ (C*((((2:ℝ)^n)^3)^2*axial ν (2^n)))^2 := pow_le_pow_left₀ hB.le h₂ 2
  have h₄ : κ 0*κ 1*κ 2*κ 3*c*((((2:ℝ)^n)^3)^4*axial ν (2^n)^2) ≤
      ((T 0).card:ℝ)*(((T 1).card:ℝ)*(((T 2).card:ℝ)*(((T 3).card:ℝ)*(c*axial ν (2^n)^2)))) := by
    have g (j : Fin 4) : κ j*((2:ℝ)^n)^3 ≤ ((T j).card:ℝ) := hi₂ j
    have p (j : Fin 4) : 0 ≤ κ j*((2:ℝ)^n)^3 := by have := hκ j; positivity
    have q := mul_le_mul (g 0) (mul_le_mul (g 1) (mul_le_mul (g 2) (mul_le_mul_of_nonneg_right (g 3)
      (by positivity : 0 ≤ c*axial ν (2^n)^2)) (mul_nonneg (p 3) (by positivity)) (Nat.cast_nonneg _))
        (mul_nonneg (p 2) (mul_nonneg (p 3) (by positivity))) (Nat.cast_nonneg _))
          (mul_nonneg (p 1) (mul_nonneg (p 2) (mul_nonneg (p 3) (by positivity)))) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) q
    ring
  have h₅ := mul_le_mul_of_nonneg_left h₃ hκ'.le
  have h₆ : κ 0*κ 1*κ 2*κ 3*c/C^2*(C*((((2:ℝ)^n)^3)^2*axial ν (2^n)))^2 =
      κ 0*κ 1*κ 2*κ 3*c*((((2:ℝ)^n)^3)^4*axial ν (2^n)^2) := by field_simp
  linarith only [hi,h₁,h₄,h₅,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
