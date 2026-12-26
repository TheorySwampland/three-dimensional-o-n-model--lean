module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Gaze
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Leg

/-! The words of one leg, of two legs, of one arm, of a crossed mark and of two arms, with the legs smeared and all marks at points. Each of them converges along moving sites as long as the marks are distinct and stay away from the leg windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel)
open Harmonic.Limit (Joint value)
open Harmonic.Spatial (point point_dist Lift)
open Harmonic.Volume (major)
open Harmonic.Scale (Gap)
open Qualification (amplitude amplitude_pos)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b : Point 2 → ℝ}

/-- The critical state with one common scaling limit. -/
structure World (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (U : Ultrafilter ι) (v : ι → ℕ) : Prop where
  joint : Joint ν η U v
  scope : ∃ P, Long.Profile.Scope ν η P ∧ ∀ᶠ i in (U : Filter ι), P (v i)
  pos : 0 < η
  small : η < 1/8
  blow : ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ y : Point 2, y ≠ 0 → ‖y‖ ≤ δ →
    K ≤ Harmonic.Pair.profile ν (U:Filter ι) v .magnetic y

theorem Leg.bump (hb : Leg t b) : ∃ (M : ℝ) (L : ℕ), Bump b M L := by
  obtain ⟨M,hM⟩ := hb.continuous.bounded_above_of_compact_support hb.compact
  obtain ⟨R,hR⟩ := hb.compact.isCompact.isBounded.exists_norm_le
  obtain ⟨L,hL⟩ := exists_nat_ge R
  exact ⟨M,L,hb.nonneg,fun X => (le_abs_self _).trans (hM X),fun X hX => (hR X (subset_tsupport _ hX)).trans hL⟩

theorem Leg.bump_pair (ha : Leg t a) (hb : Leg t b) : ∃ (M : ℝ) (L : ℕ), ∀ k, Bump (![a,b] k) M L := by
  obtain ⟨M,L,h₁⟩ := ha.bump
  obtain ⟨M',L',h₂⟩ := hb.bump
  refine ⟨max M M',max L L',fun k => ?_⟩
  fin_cases k
  exacts [h₁.enlarge (le_max_left ..) (le_max_left ..),h₂.enlarge (le_max_right ..) (le_max_right ..)]

/-- A leg q and a site x of positive sign, and a double at y. -/
def armLabels : Unit ⊕ Fin 2 → Label := Sum.elim (fun _ => .plus) ![.plus,.doubleMinus]

/-- One leg of each sign, a negative double at x and a positive double at y. -/
def crossLabels : Fin 2 ⊕ Fin 2 → Label := Sum.elim ![.plus,.minus] ![.doubleMinus,.doublePlus]

/-- Two negative legs, a negative double at x and positive doubles at y and z. -/
def bothLabels : Fin 2 ⊕ Fin 3 → Label := Sum.elim ![.minus,.minus] ![.doubleMinus,.doublePlus,.doublePlus]

/-- Points within t which are pairwise distinct. -/
def spots (l : Type) (t : ℝ) : Set (l → Point 2) := {Z | (∀ j, ‖Z j‖ < t) ∧ Function.Injective Z}

theorem spots_open (l : Type) [Fintype l] (t : ℝ) : IsOpen (spots l t) := by
  have h : spots l t = (⋂ j, {Z | ‖Z j‖ < t}) ∩ ⋂ p : {p : l × l // p.1 ≠ p.2}, {Z | Z p.val.1 ≠ Z p.val.2} := by
    ext Z
    simp only [spots,mem_ofPred_eq,mem_inter_iff,mem_iInter,Subtype.forall,Prod.forall]
    exact and_congr_right fun _ => ⟨fun h i j hij he => hij (h he),fun h i j he => by
      by_contra hij; exact h i j hij he⟩
  rw [h]
  exact (isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const).inter
    (isOpen_iInter_of_finite fun p => isOpen_ne_fun (continuous_apply _) (continuous_apply _))

/-- Moving sites keep a definite distance from the legs and from each other. -/
theorem clearance {l : Type} [Fintype l] {Z : l → Point 2} (hZ : Z ∈ spots l t) {z : ι → l → Site}
    (hz : Lift (U:Filter ι) v z Z) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in U, (∀ j, ∀ w : Site, t ≤ ‖point (v i) w‖ →
      δ*(2:ℝ)^(v i) ≤ dist w (z i j)) ∧ (∀ j k, j ≠ k → δ*(2:ℝ)^(v i) ≤ dist (z i j) (z i k)) ∧
        ∀ j, ‖point (v i) (z i j)‖ ≤ t := by
  obtain ⟨δ,hδ,h₁,h₂⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ j, ‖Z j‖+2*δ ≤ t) ∧ ∀ j k, j ≠ k → 3*δ ≤ dist (Z j) (Z k) := by
    have g₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, ‖Z j‖+2*δ ≤ t := eventually_all.mpr fun j => by
      have : Tendsto (fun δ : ℝ => ‖Z j‖+2*δ) (𝓝[>] 0) (𝓝 (‖Z j‖+2*0)) :=
        ((by fun_prop : Continuous fun δ : ℝ => ‖Z j‖+2*δ).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [mul_zero,add_zero] at this
      exact (this.eventually (gt_mem_nhds (hZ.1 j))).mono fun _ h => h.le
    have g₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k → 3*δ ≤ dist (Z j) (Z k) := eventually_all.mpr fun j =>
      eventually_all.mpr fun k => by
        by_cases hjk : j = k
        · exact .of_forall fun _ h => absurd hjk h
        have : Tendsto (fun δ : ℝ => 3*δ) (𝓝[>] 0) (𝓝 (3*0)) :=
          ((by fun_prop : Continuous fun δ : ℝ => 3*δ).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [mul_zero] at this
        exact (this.eventually (gt_mem_nhds (dist_pos.mpr fun h => hjk (hZ.2 h)))).mono fun _ h _ => h.le
    obtain ⟨δ,⟨h₁,h₂⟩,h₃⟩ := ((g₁.and g₂).and self_mem_nhdsWithin).exists
    exact ⟨δ,h₃,h₁,h₂⟩
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_all.mpr fun j => Metric.tendsto_nhds.mp (hz j) δ hδ] with i hi
  have hp : (0:ℝ) < 2^(v i) := by positivity
  refine ⟨fun j w hw => ?_,fun j k hjk => ?_,fun j => ?_⟩
  · rw [← le_div_iff₀ hp,← point_dist]
    have h₃ := dist_triangle (point (v i) w) (point (v i) (z i j)) (Z j)
    have h₄ := norm_sub_norm_le (point (v i) w) (Z j)
    rw [← dist_eq_norm] at h₄
    linarith only [h₃,h₄,hi j,h₁ j,hw]
  · rw [← le_div_iff₀ hp,← point_dist]
    have h₃ := dist_triangle4 (Z j) (point (v i) (z i j)) (point (v i) (z i k)) (Z k)
    have h₄ := hi j
    rw [dist_comm] at h₄
    linarith only [h₃,h₄,hi k,h₂ j k hjk]
  · have h₃ := norm_sub_norm_le (point (v i) (z i j)) (Z j)
    rw [← dist_eq_norm] at h₃
    linarith only [h₃,hi j,h₁ j,hδ]

theorem in_box {n L : ℕ} {w : Site} (h : ‖point n w‖ ≤ L) : w ∈ box (L*2^n) := by
  rw [Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)] at h
  exact Critical.mem_box_norm.mpr (h.trans_eq (by push_cast; rfl))

theorem box_grow {n L L' : ℕ} (h : L ≤ L') {w : Site} (hw : w ∈ box (L*2^n)) : w ∈ box (L'*2^n) :=
  Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hw).trans (by exact_mod_cast Nat.mul_le_mul_right _ h))

variable (W : World ν η U v)
include W

theorem good_leg (hb : Leg t b) : Good ν U v (fun _ : Unit => b) armLabel (spots Unit t) := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := hb.bump
  refine Good.intro W.joint.grows (fun Z hZ => hZ.2) fun Z hZ z hz => ?_
  obtain ⟨δ,hδ,hh⟩ := clearance hZ hz
  refine (fun key => ⟨key.1,key.2.1⟩) (separated_limit_on W.joint hscope hindex W.pos W.small hδ (fun _ : Unit => hb.continuous) (fun _ => hB) armLabel hz hZ.2
    (hh.mono fun i hi x hx j k hjk => by
      rcases j with j | j <;> rcases k with k | k
      · exact absurd rfl hjk
      · exact hi.1 k _ (hb.clear _ (hx j))
      · rw [dist_comm]; exact hi.1 j _ (hb.clear _ (hx k))
      · exact absurd rfl hjk))

theorem good_arm (hb : Leg t b) : Good ν U v (fun _ : Unit => b) armLabels (spots (Fin 2) t) := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := hb.bump
  refine Good.intro W.joint.grows (fun Z hZ => hZ.2) fun Z hZ z hz => ?_
  obtain ⟨δ,hδ,hh⟩ := clearance hZ hz
  refine (fun key => ⟨key.1,key.2.1⟩) (separated_limit_on W.joint hscope hindex W.pos W.small hδ (fun _ : Unit => hb.continuous) (fun _ => hB) armLabels hz hZ.2
    (hh.mono fun i hi x hx j k hjk => by
      rcases j with j | j <;> rcases k with k | k
      · exact absurd rfl hjk
      · exact hi.1 k _ (hb.clear _ (hx j))
      · rw [dist_comm]; exact hi.1 j _ (hb.clear _ (hx k))
      · exact hi.2.1 j k fun h => hjk (by rw [h])))

theorem good_legs (ha : Leg t a) (hb : Leg t b) : Good ν U v ![a,b] crossLabel (spots Unit t) := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := ha.bump_pair hb
  refine Good.intro W.joint.grows (fun Z hZ => hZ.2) fun Z hZ z hz => ?_
  have hd : 0 < t-‖Z ()‖ := sub_pos.mpr (hZ.1 ())
  have far {c : Point 2 → ℝ} (hc : Leg t c) (Y : Point 2) (hY : c Y ≠ 0) : t-‖Z ()‖ ≤ dist Y (Z ()) := by
    rw [dist_eq_norm]
    linarith only [hc.clear Y hY,norm_sub_norm_le Y (Z ())]
  exact (fun key => ⟨key.1,key.2.1⟩) (cross_limit_on W.joint hscope hindex W.pos W.small hd ha.continuous hb.continuous
    (hB 0) (hB 1) (hz ()) (far ha) (far hb))

omit W in
theorem crossLabels_kernel (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (y : Fin 2 → Site) (z : Fin 2 → Site) :
    kernel ν R crossLabels (Sum.elim y z) = mixed ν (z 1) (z 0) (y 0) (y 1)/(amplitude ν R^2*axial ν R) := by
  have h₁ : Harmonic.value ν crossLabels (Sum.elim y z) = mixed ν (z 1) (z 0) (y 0) (y 1) := by
    rw [Harmonic.value,Harmonic.product,Fintype.prod_sum_type,Fin.prod_univ_two,Fin.prod_univ_two,mixed]
    change Dipole.corr ν (evaluation (y 0)*(evaluation (y 1))⁻¹*((evaluation (z 0)^2)⁻¹*evaluation (z 1)^2)) = _
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
    abel
  have h₂ : Harmonic.norm ν R crossLabels = amplitude ν R^2*axial ν R := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_sum_type,Fin.prod_univ_two,Fin.prod_univ_two]
    change Real.sqrt (axial ν R)*Real.sqrt (axial ν R)*(amplitude ν R*amplitude ν R) = _
    rw [Real.mul_self_sqrt (Threshold.axial_pos hν R).le]
    ring
  rw [kernel,h₁,h₂]

omit W in
theorem bothLabels_kernel (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (y : Fin 2 → Site) (z : Fin 3 → Site) :
    kernel ν R bothLabels (Sum.elim y z) = triple ν (z 1) (z 2) (z 0) (y 0) (y 1)/(amplitude ν R^3*axial ν R) := by
  have h₁ : Harmonic.value ν bothLabels (Sum.elim y z) = triple ν (z 1) (z 2) (z 0) (y 0) (y 1) := by
    rw [Harmonic.value,Harmonic.product,Fintype.prod_sum_type,Fin.prod_univ_two,Fin.prod_univ_three,triple]
    change Dipole.corr ν ((evaluation (y 0))⁻¹*(evaluation (y 1))⁻¹*((evaluation (z 0)^2)⁻¹*evaluation (z 1)^2*
      evaluation (z 2)^2)) = _
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
    abel
  have h₂ : Harmonic.norm ν R bothLabels = amplitude ν R^3*axial ν R := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_sum_type,Fin.prod_univ_two,Fin.prod_univ_three]
    change Real.sqrt (axial ν R)*Real.sqrt (axial ν R)*(amplitude ν R*amplitude ν R*amplitude ν R) = _
    rw [Real.mul_self_sqrt (Threshold.axial_pos hν R).le]
    ring
  rw [kernel,h₁,h₂]

theorem good_cross (ha : Leg t a) (hb : Leg t b) : Good ν U v ![a,b] crossLabels (spots (Fin 2) t) := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := ha.bump_pair hb
  have hν := W.joint.free
  have hc (k : Fin 2) : Continuous (![a,b] k) := by fin_cases k; exacts [ha.continuous,hb.continuous]
  obtain ⟨T,hT⟩ := exists_nat_ge t
  let L' := max L T
  obtain ⟨C,hC,hpair⟩ := pair_bound hν W.pos.le
  refine Good.intro W.joint.grows (fun Z hZ => hZ.2) fun Z hZ z hz => ?_
  obtain ⟨δ,hδ,hh⟩ := clearance hZ hz
  obtain ⟨c,K,hc₀,hK,hu⟩ := unitary_on W.joint hscope hindex W.pos W.small hδ L'
  let D := (K^2+K^3)/c
  have hD : 0 < D := by positivity
  have hB' : IntegrableOn (fun Y : Fin 2 → Point 2 => D*(1+major (9*C) (Y 0-Y 1))) (Metric.closedBall 0 ((L:ℝ)+1)) :=
    ((integrableOn_const (measure_closedBall_lt_top.ne)).add (integrable_pair _ _)).const_mul D
  refine smear_limit W.joint (Nat.cast_nonneg L) hc (fun k => (hB k).support) crossLabels hz hZ.2 hB' (fun Y => by
    change 0 ≤ D*(1+major (9*C) (Y 0-Y 1))
    unfold major
    positivity) ?_
  filter_upwards [hh,hu,W.joint.grows.eventually hpair,W.joint.selected] with i ⟨h₁,h₂,h₃⟩ hU hq hsel Y _ hY hy
  have hA := Threshold.axial_pos hν (2^(v i))
  have hG : 0 < amplitude ν (2^(v i))^2*axial ν (2^(v i)) := mul_pos (pow_pos (amplitude_pos hν _) 2) hA
  rw [crossLabels_kernel hν,div_le_iff₀ hG]
  let y := cells (v i) Y
  have hbox (k : Fin 2) : y k ∈ box (L'*2^(v i)) := box_grow (le_max_left ..)
    ((hB k).lattice (hy k))
  have hzb (j : Fin 2) : z i j ∈ box (L'*2^(v i)) := in_box ((h₃ j).trans (hT.trans
    (by exact_mod_cast le_max_right L T)))
  have hm := hU.mixed_le hν hc₀ hK (hzb 1) (hzb 0) (hbox 0) (hbox 1) (h₂ 1 0 (by decide))
    (h₁ 1 _ (hb.clear _ (hy 1))) (h₁ 0 _ (ha.clear _ (hy 0)))
  have hne : Y 0 ≠ Y 1 := fun he => by
    have := (Sum.elim_injective.mp hY).1 he
    exact absurd this (by decide)
  have hc := pair_cells hC (hq hsel) hne
  rw [div_le_iff₀ hA] at hc
  refine hm.trans ?_
  have h₃ := mul_le_mul_of_nonneg_left hc (mul_nonneg hD.le (sq_nonneg (amplitude ν (2^(v i)))))
  change D*(amplitude ν (2^(v i))^2*(axial ν (2^(v i))+twoPoint ν (Harmonic.Spatial.index (v i) (Y 0)-
    Harmonic.Spatial.index (v i) (Y 1)))) ≤ _
  linarith only [h₃]

theorem good_both (ha : Leg t a) (hb : Leg t b) : Good ν U v ![a,b] bothLabels (spots (Fin 3) t) := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := ha.bump_pair hb
  have hν := W.joint.free
  have hc (k : Fin 2) : Continuous (![a,b] k) := by fin_cases k; exacts [ha.continuous,hb.continuous]
  obtain ⟨T,hT⟩ := exists_nat_ge t
  let L' := max L T
  refine Good.intro W.joint.grows (fun Z hZ => hZ.2) fun Z hZ z hz => ?_
  obtain ⟨δ,hδ,hh⟩ := clearance hZ hz
  obtain ⟨c,K,hc₀,hK,hu⟩ := unitary_on W.joint hscope hindex W.pos W.small hδ L'
  refine (fun key => ⟨key.1,key.2.1⟩) (bounded_limit W.joint hc hB bothLabels hz hZ.2
    (K := 4*K^3*(2*K+1)/c^2) (by positivity) ?_)
  filter_upwards [hh,hu] with i ⟨h₁,h₂,h₃⟩ hU y hy
  have hG : 0 < amplitude ν (2^(v i))^3*axial ν (2^(v i)) :=
    mul_pos (pow_pos (amplitude_pos hν _) 3) (Threshold.axial_pos hν _)
  rw [bothLabels_kernel hν,div_le_iff₀ hG]
  have hbox (k : Fin 2) : y k ∈ box (L'*2^(v i)) := box_grow (le_max_left ..)
    ((hB k).lattice (hy k))
  have hzb (j : Fin 3) : z i j ∈ box (L'*2^(v i)) := in_box ((h₃ j).trans (hT.trans
    (by exact_mod_cast le_max_right L T)))
  refine hU.triple_le hν hc₀ hK (hzb 1) (hzb 2) (hzb 0) (hbox 0) (hbox 1) fun w hw => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  have e₀ := ha.clear _ (hy 0)
  have e₁ := hb.clear _ (hy 1)
  rcases hw with rfl | rfl | rfl
  · exact ⟨h₂ 1 0 (by decide),h₂ 2 0 (by decide)⟩
  · exact ⟨by rw [dist_comm]; exact h₁ 1 _ e₀,by rw [dist_comm]; exact h₁ 2 _ e₀⟩
  · exact ⟨by rw [dist_comm]; exact h₁ 1 _ e₁,by rw [dist_comm]; exact h₁ 2 _ e₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
