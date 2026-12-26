module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Value
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Read
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Peel

/-! Limits of the words with all marks and legs smeared and one site moving. Each limit is an integral of the readings with the marks at points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel)
open Harmonic.Spatial (point point_dist Lift)
open Harmonic.Scale (Gap)
open Qualification (amplitude amplitude_pos)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {a b ψ : Point 2 → ℝ} {X : Point 2} {x : ι → Site}

/-- A continuous mark near the origin at distance δ from the point X. -/
structure Around (r δ : ℝ) (X : Point 2) (ψ : Point 2 → ℝ) : Prop where
  continuous : Continuous ψ
  nonneg : 0 ≤ ψ
  inside : ∀ Y, ψ Y ≠ 0 → ‖Y‖ ≤ r
  away : ∀ Y, ψ Y ≠ 0 → δ ≤ dist Y X

theorem Around.compact (h : Around r δ X ψ) : HasCompactSupport ψ :=
  HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun z hz => by
    by_contra hn
    exact hz (mem_closedBall_zero_iff.mpr (h.inside z hn))

theorem Around.bump (h : Around r δ X ψ) : ∃ (M : ℝ) (L : ℕ), Bump ψ M L := by
  obtain ⟨M,hM⟩ := h.continuous.bounded_above_of_compact_support h.compact
  obtain ⟨L,hL⟩ := exists_nat_ge r
  exact ⟨M,L,h.nonneg,fun X => (le_abs_self _).trans (hM X),fun X hX => (h.inside X hX).trans hL⟩

theorem leg_far (ha : Leg t a) {Y Z : Point 2} (hY : a Y ≠ 0) (hZ : ‖Z‖ ≤ r) : t-r ≤ dist Y Z := by
  rw [dist_eq_norm]
  linarith only [ha.clear Y hY,norm_sub_norm_le Y Z,hZ]

theorem common_bump {k : ℕ} {p : Fin k → Point 2 → ℝ} (h : ∀ j, ∃ (M : ℝ) (L : ℕ), Bump (p j) M L) :
    ∃ (M : ℝ) (L : ℕ), ∀ j, Bump (p j) M L := by
  choose M L hB using h
  obtain ⟨M',hM⟩ := (Set.finite_range M).bddAbove
  obtain ⟨L',hL⟩ := (Set.finite_range L).bddAbove
  exact ⟨M',L',fun j => (hB j).enlarge (hM (mem_range_self j)) (hL (mem_range_self j))⟩

variable (W : World ν η U v)
include W

/-- One arm with a smeared mark. -/
theorem full_side (hψ : Around r δ X ψ) (ha : Leg t a) (hδ : 0 < δ) (hr : r < t) (hX : ‖X‖ ≤ r)
    (hx : Tendsto (fun i => point (v i) (x i)) U (𝓝 X)) :
    Tendsto (fun i => smear ν (v i) ![ψ,a] sideLabels fun _ => x i) U
      (𝓝 (∫ y, ψ y*gaze ν U v (fun _ : Unit => a) armLabels ![X,y])) := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := common_bump (p := ![ψ,a]) fun j => by fin_cases j; exacts [hψ.bump,ha.bump]
  have hd : 0 < min δ (t-r)/2 := half_pos (lt_min hδ (sub_pos.mpr hr))
  have near := Metric.tendsto_nhds.mp hx _ hd
  have key := separated_limit_on W.joint hscope hindex W.pos W.small hd (fun k : Fin 2 => by
    fin_cases k; exacts [hψ.continuous,ha.continuous]) hB sideLabels (z := fun i _ => x i) (Z := fun _ : Unit => X)
      (fun _ => hx) (fun _ _ _ => rfl) (near.mono fun i hi y hy => by
        have hp : (0:ℝ) < 2^(v i) := by positivity
        have h₀ : ψ (point (v i) (y 0)) ≠ 0 := hy 0
        have h₁ : a (point (v i) (y 1)) ≠ 0 := hy 1
        have far {w w' : Site} (h : min δ (t-r)/2 ≤ dist (point (v i) w) (point (v i) w')) :
            min δ (t-r)/2*(2:ℝ)^(v i) ≤ dist w w' := by rwa [point_dist,le_div_iff₀ hp] at h
        have e₁ : min δ (t-r)/2 ≤ dist (point (v i) (y 0)) (point (v i) (y 1)) := by
          rw [dist_comm]
          linarith only [leg_far ha h₁ (hψ.inside _ h₀),min_le_right δ (t-r),hd]
        have e₂ (Y : Point 2) (hY : min δ (t-r) ≤ dist Y X) : min δ (t-r)/2 ≤ dist Y (point (v i) (x i)) := by
          have := dist_triangle Y (point (v i) (x i)) X
          linarith only [this,hi,hY]
        have e₃ := e₂ _ ((min_le_left ..).trans (hψ.away _ h₀))
        have e₄ := e₂ _ ((min_le_right ..).trans (leg_far ha h₁ hX))
        intro j k hjk
        rcases j with j | j <;> rcases k with k | k
        · fin_cases j <;> fin_cases k
          · exact absurd rfl hjk
          · exact far e₁
          · exact far (by rw [dist_comm]; exact e₁)
          · exact absurd rfl hjk
        · fin_cases j; exacts [far e₃,far e₄]
        · fin_cases k; exacts [far (by rw [dist_comm]; exact e₃),far (by rw [dist_comm]; exact e₄)]
        · exact absurd rfl hjk)
  have hs : (∫ Y, weighted ν (U:Filter ι) v ![ψ,a] sideLabels (Sum.elim Y fun _ => X)) =
      ∫ y, ψ y*gaze ν U v (fun _ : Unit => a) armLabels ![X,y] := by
    let e : Fin 1 ⊕ Fin 2 ≃ Fin 2 ⊕ Unit := ⟨Sum.elim (fun _ => .inl 1) ![.inr (),.inl 0],
      Sum.elim ![.inr 1,.inl 0] fun _ => .inr 0,fun j => by rcases j with j | j <;> fin_cases j <;> rfl,
      fun j => by rcases j with j | j <;> fin_cases j <;> rfl⟩
    have h₁ := (gaze_peel e (Z := fun _ => X) (fun y => ![X,y]) (fun y Y => by
      funext j; rcases j with j | j <;> fin_cases j <;> rfl) key.1).2.1
    refine h₁.trans (integral_congr_ae (.of_forall fun y => congrArg (ψ y*·) ?_))
    refine (gaze_rename (Equiv.ofUnique Unit (Fin 1)) _ _ _).symm.trans ?_
    refine congrArg₂ (fun p q => gaze ν U v p q ![X,y]) rfl (funext fun j => ?_)
    rcases j with j | j <;> fin_cases j <;> rfl
  rw [← hs]
  exact key.2.1

omit W in
theorem pair_word (h : Harmonic.Limit.Joint ν η U v) (m : Harmonic.Pair.Mode) {Y X : Point 2} (hY : Y ≠ X)
    {q : Unit ⊕ Unit → Label} (hq : q = Sum.elim (fun _ => Harmonic.Pair.labels m 0) fun _ => Harmonic.Pair.labels m 1) :
    Harmonic.Limit.value ν (U:Filter ι) v q (Sum.elim (fun _ => Y) fun _ => X) =
      Harmonic.Pair.profile ν (U:Filter ι) v m (Y-X) := by
  let e : Unit ⊕ Unit ≃ Fin 2 := ⟨Sum.elim (fun _ => 0) fun _ => 1,![.inl (),.inr ()],
    fun j => by rcases j with j | j <;> rfl,fun j => by fin_cases j <;> rfl⟩
  have h₁ : q = Harmonic.Pair.labels m ∘ e := by rw [hq]; funext j; rcases j with j | j <;> rfl
  have h₂ : (Sum.elim (fun _ => Y) fun _ => X : Unit ⊕ Unit → Point 2) = ![Y,X] ∘ e := by
    funext j; rcases j with j | j <;> rfl
  have h₃ : Function.Injective ![Y-X,0] := Harmonic.Pair.distinct (sub_ne_zero.mpr hY)
  have h₄ : ![Y,X] = fun j => ![Y-X,0] j+X := by funext j; fin_cases j <;> simp
  rw [h₁,h₂,value_relabel,h₄,value_move h _ h₃]
  rfl

/-- One smeared double against the double at the site. -/
theorem full_ring (hψ : Around r δ X ψ) (hδ : 0 < δ) (hx : Tendsto (fun i => point (v i) (x i)) U (𝓝 X)) :
    Tendsto (fun i => smear ν (v i) (fun _ : Unit => ψ) ringLabels fun _ => x i) U
      (𝓝 (∫ y, ψ y*ringValue ν U v (y-X))) := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := hψ.bump
  have near := Metric.tendsto_nhds.mp hx _ (half_pos hδ)
  have key := separated_limit_on W.joint hscope hindex W.pos W.small (half_pos hδ) (fun _ : Unit => hψ.continuous) (fun _ => hB)
    ringLabels (z := fun i _ => x i) (Z := fun _ : Unit => X) (fun _ => hx) (fun _ _ _ => rfl)
      (near.mono fun i hi y hy => by
        have hp : (0:ℝ) < 2^(v i) := by positivity
        have e₃ : δ/2*(2:ℝ)^(v i) ≤ dist (y ()) (x i) := by
          rw [← le_div_iff₀ hp,← point_dist]
          have := dist_triangle (point (v i) (y ())) (point (v i) (x i)) X
          linarith only [this,hi,hψ.away _ (hy ())]
        intro j k hjk
        rcases j with j | j <;> rcases k with k | k
        · exact absurd rfl hjk
        · exact e₃
        · rw [dist_comm]; exact e₃
        · exact absurd rfl hjk)
  have hs : (∫ Y, weighted ν (U:Filter ι) v (fun _ : Unit => ψ) ringLabels (Sum.elim Y fun _ => X)) =
      ∫ y, ψ y*ringValue ν U v (y-X) := by
    rw [← integral_unit]
    refine integral_congr_ae (.of_forall fun Y => ?_)
    simp only [weighted,Fintype.prod_unique]
    by_cases h₀ : ψ (Y ()) = 0
    · change ψ (Y ())*_ = ψ (Y ())*_
      rw [h₀,zero_mul,zero_mul]
    have hne : Y () ≠ X := fun he => by
      have := hψ.away _ h₀
      rw [he,dist_self] at this
      linarith only [this,hδ]
    exact congrArg (ψ (Y ())*·) (pair_word W.joint .double hne rfl)
  rw [← hs]
  exact key.2.1

/-- One crossed mark with all windows smeared. -/
theorem full_mixed (hψ : Around r δ X ψ) (ha : Leg t a) (hb : Leg t b) (hδ : 0 < δ) (hr : r < t) (hX : ‖X‖ ≤ r)
    (hx : Tendsto (fun i => point (v i) (x i)) U (𝓝 X)) :
    Tendsto (fun i => smear ν (v i) ![ψ,a,b] mixedLabel fun _ => x i) U
        (𝓝 (∫ y, ψ y*gaze ν U v ![a,b] crossLabels ![X,y])) ∧
      Integrable fun y => ψ y*gaze ν U v ![a,b] crossLabels ![X,y] := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := common_bump (p := ![ψ,a,b]) fun j => by fin_cases j; exacts [hψ.bump,ha.bump,hb.bump]
  have hd : 0 < min δ (t-r) := lt_min hδ (sub_pos.mpr hr)
  have key := mixed_limit_on W.joint hscope hindex W.pos W.small hd (fun k => by
    fin_cases k; exacts [hψ.continuous,ha.continuous,hb.continuous]) hB hx
      (fun Y hY => (min_le_left ..).trans (hψ.away Y hY)) (fun Y hY => (min_le_right ..).trans (leg_far ha hY hX))
        fun Y Z hY hZ => (min_le_right ..).trans (leg_far hb hY (hψ.inside Z hZ))
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 3 ⊕ Unit := ⟨Sum.elim ![.inl 1,.inl 2] ![.inr (),.inl 0],
    Sum.elim ![.inr 1,.inl 0,.inl 1] fun _ => .inr 0,fun j => by rcases j with j | j <;> fin_cases j <;> rfl,
    fun j => by rcases j with j | j <;> fin_cases j <;> rfl⟩
  have h₁ := gaze_peel e (Z := fun _ => X) (fun y => ![X,y]) (fun y Y => by
    funext j; rcases j with j | j <;> fin_cases j <;> rfl) key.1
  have hl : mixedLabel ∘ e = crossLabels := by funext j; rcases j with j | j <;> fin_cases j <;> rfl
  have hp : (fun k : Fin 2 => ![ψ,a,b] k.succ) = ![a,b] := by funext k; fin_cases k <;> rfl
  rw [hl,hp] at h₁
  exact ⟨h₁.2.1 ▸ key.2.1,h₁.1⟩

/-- Two marks and two arms with all windows smeared. -/
theorem full_triple (hψ : Around r δ X ψ) (hb : Leg t b) (hδ : 0 < δ) (hr : r < t)
    (hx : Tendsto (fun i => point (v i) (x i)) U (𝓝 X)) :
    Tendsto (fun i => smear ν (v i) ![ψ,ψ,b,b] tripleLabel fun _ => x i) U
        (𝓝 (∫ y, ψ y*∫ z, ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z])) ∧
      Integrable (fun y => ψ y*∫ z, ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z]) ∧
        ∀ᵐ y, ψ y ≠ 0 → Integrable fun z => ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z] := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := common_bump (p := ![ψ,ψ,b,b]) fun j => by
    fin_cases j; exacts [hψ.bump,hψ.bump,hb.bump,hb.bump]
  have hd : 0 < min δ (t-r) := lt_min hδ (sub_pos.mpr hr)
  have hs (Y : Point 2) (hY : ψ Y ≠ 0) : min δ (t-r) ≤ dist Y X ∧ ∀ k : Fin 2, ∀ Z, ![b,b] k Z ≠ 0 →
      min δ (t-r) ≤ dist Y Z := ⟨(min_le_left ..).trans (hψ.away Y hY),fun k Z hZ => by
    rw [dist_comm]
    refine (min_le_right ..).trans (leg_far hb (?_ : b Z ≠ 0) (hψ.inside Y hY))
    fin_cases k <;> exact hZ⟩
  have key := triple_limit_on W.joint hscope hindex W.pos W.small hd (fun k => by
    fin_cases k; exacts [hψ.continuous,hψ.continuous,hb.continuous,hb.continuous]) hB hx
      fun j Y hY => hs Y (by fin_cases j <;> exact hY)
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 4 ⊕ Unit := ⟨Sum.elim ![.inl 1,.inl 2,.inl 3] ![.inr (),.inl 0],
    Sum.elim ![.inr 1,.inl 0,.inl 1,.inl 2] fun _ => .inr 0,fun j => by rcases j with j | j <;> fin_cases j <;> rfl,
    fun j => by rcases j with j | j <;> fin_cases j <;> rfl⟩
  have h₁ := gaze_peel e (Z := fun _ => X) (fun y => ![X,y]) (fun y Y => by
    funext j; rcases j with j | j <;> fin_cases j <;> rfl) key.1
  let e' : Fin 2 ⊕ Fin 3 ≃ Fin 3 ⊕ Fin 2 := ⟨Sum.elim ![.inl 1,.inl 2] ![.inr 0,.inr 1,.inl 0],
    Sum.elim ![.inr 2,.inl 0,.inl 1] ![.inr 0,.inr 1],fun j => by rcases j with j | j <;> fin_cases j <;> rfl,
    fun j => by rcases j with j | j <;> fin_cases j <;> rfl⟩
  have hl : (tripleLabel ∘ e) ∘ e' = bothLabels := by funext j; rcases j with j | j <;> fin_cases j <;> rfl
  have hp : (fun k : Fin 2 => ![ψ,ψ,b,b] k.succ.succ) = ![b,b] := by funext k; fin_cases k <;> rfl
  have h₂ : ∀ᵐ y, ψ y ≠ 0 → (Integrable fun z => ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z]) ∧
      gaze ν U v (fun k : Fin 3 => ![ψ,ψ,b,b] k.succ) (tripleLabel ∘ e) ![X,y] =
        ∫ z, ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z] := h₁.2.2.mono fun y hy h₀ => by
    have h₃ := gaze_peel e' (Z := ![X,y]) (fun z => ![X,y,z]) (fun z Y => by
      funext j; rcases j with j | j <;> fin_cases j <;> rfl) (hy h₀)
    rw [hl,hp] at h₃
    exact ⟨h₃.1,h₃.2.1⟩
  have h₄ : (fun y => ψ y*gaze ν U v (fun k : Fin 3 => ![ψ,ψ,b,b] k.succ) (tripleLabel ∘ e) ![X,y]) =ᵐ[volume]
      fun y => ψ y*∫ z, ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z] := h₂.mono fun y hy => by
    by_cases h₀ : ψ y = 0
    · simp only [h₀,zero_mul]
    · simp only [(hy h₀).2]
  refine ⟨?_,h₁.1.congr h₄,h₂.mono fun y hy h₀ => (hy h₀).1⟩
  have h₅ := h₁.2.1.trans (integral_congr_ae h₄)
  rw [← h₅]
  exact key.2.1

omit W in
theorem head_kernel (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (y : Fin 3 → Site) (z : Empty → Site) :
    kernel ν R headLabels (Sum.elim y z) = vertex ν (y 1) (y 2) (y 0)/(axial ν R*amplitude ν R) := by
  have h₁ : Harmonic.value ν headLabels (Sum.elim y z) = vertex ν (y 1) (y 2) (y 0) := by
    rw [Harmonic.value,Harmonic.product,Fintype.prod_sum_type,Fin.prod_univ_three,Fintype.prod_empty,vertex,mul_one]
    change Dipole.corr ν ((evaluation (y 0)^2)⁻¹*evaluation (y 1)*evaluation (y 2)) = _
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
    abel
  have h₂ : Harmonic.norm ν R headLabels = axial ν R*amplitude ν R := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_sum_type,Fin.prod_univ_three,Fintype.prod_empty,mul_one]
    change amplitude ν R*Real.sqrt (axial ν R)*Real.sqrt (axial ν R) = _
    rw [mul_assoc,Real.mul_self_sqrt (Threshold.axial_pos hν R).le,mul_comm]
  rw [kernel,h₁,h₂]

/-- One smeared double between two smeared legs. -/
theorem full_head (hψ : Around r δ X ψ) (hb : Leg t b) (hr : r < t) :
    Tendsto (fun i => smear ν (v i) ![ψ,b,b] headLabels Empty.elim) U (𝓝 (∫ y, ψ y*legsValue ν U v b b y)) ∧
      Integrable fun y => ψ y*legsValue ν U v b b y := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := common_bump (p := ![ψ,b,b]) fun j => by fin_cases j; exacts [hψ.bump,hb.bump,hb.bump]
  have hν := W.joint.free
  obtain ⟨K,hK,hv⟩ := vertex_bound_on W.joint hscope hindex W.pos W.small (sub_pos.mpr hr) L
  have key := bounded_limit W.joint (fun k => by
    fin_cases k; exacts [hψ.continuous,hb.continuous,hb.continuous]) hB headLabels (z := fun _ => Empty.elim)
      (Z := Empty.elim) (fun j => j.elim) (fun j => j.elim) hK.le (hv.mono fun i hi y hy => by
        have hp : (0:ℝ) < 2^(v i) := by positivity
        have h₀ : ψ (point (v i) (y 0)) ≠ 0 := hy 0
        have h₁ : b (point (v i) (y 1)) ≠ 0 := hy 1
        have h₂ : b (point (v i) (y 2)) ≠ 0 := hy 2
        rw [head_kernel hν,div_le_iff₀ (mul_pos (Threshold.axial_pos hν _) (amplitude_pos hν _))]
        refine hi _ ((hB 1).lattice h₁) _ ((hB 2).lattice h₂) _ ((hB 0).lattice h₀) ?_ ?_
        · rw [← le_div_iff₀ hp,← point_dist]; exact leg_far hb h₁ (hψ.inside _ h₀)
        · rw [← le_div_iff₀ hp,← point_dist]; exact leg_far hb h₂ (hψ.inside _ h₀))
  let e : Fin 2 ⊕ Unit ≃ Fin 3 ⊕ Empty := ⟨Sum.elim ![.inl 1,.inl 2] fun _ => .inl 0,
    Sum.elim ![.inr (),.inl 0,.inl 1] Empty.elim,fun j => by rcases j with j | j; fin_cases j <;> rfl; rfl,
    fun j => by rcases j with j | j; fin_cases j <;> rfl; exact j.elim⟩
  have h₁ := gaze_peel e (Z := (Empty.elim : Empty → Point 2)) (fun y => fun _ => y) (fun y Y => by
    funext j; rcases j with j | j; fin_cases j <;> rfl; rfl) key.1
  have hl : headLabels ∘ e = crossLabel := by funext j; rcases j with j | j; fin_cases j <;> rfl; rfl
  have hp : (fun k : Fin 2 => ![ψ,b,b] k.succ) = ![b,b] := by funext k; fin_cases k <;> rfl
  rw [hl,hp] at h₁
  exact ⟨h₁.2.1 ▸ key.2.1,h₁.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
