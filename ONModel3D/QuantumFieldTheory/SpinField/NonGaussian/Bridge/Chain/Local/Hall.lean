module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Full

/-! A regular family of lattice stages for the windows of one site argument. In every large box the masses at sites which converge to a point have the limits given by the words of the scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point index Lift)
open Signed (Sequence)
open Site (Numbers Attains)
open scoped Topology
variable {P ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π : Point 2 → ℝ} {a : P → Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ}

theorem Sequence.along {J S : Type} [Fintype J] [DecidableEq J] {f : Filter ι} {g : Filter S} {T : ι → Signed.Trial J}
    (h : Sequence T f) {m : S → ι} (hm : Tendsto m g f) : Sequence (fun i => T (m i)) g :=
  ⟨h.second.comp hm,fun k => (h.time k).imp fun _ hC => hm.eventually hC,
    fun S => (h.vacuum S).imp fun _ hC => hm.eventually hC⟩

/-- Sites on a large set of indices extend to all indices with the same limit. -/
theorem extend_sites {S : Set ι} {g : Ultrafilter S} (hg : Filter.map ((↑) : S → ι) g = (U:Filter ι)) (z : S → Site) {X : Point 2} (hz : Tendsto (fun i : S => point (v i) (z i)) g (𝓝 X)) :
    ∃ w : ι → Site, (∀ i : S, w i = z i) ∧ Tendsto (fun i => point (v i) (w i)) U (𝓝 X) := by
  classical
  refine ⟨fun i => if h : i ∈ S then z ⟨i,h⟩ else index (v i) X,fun i => dite_eq_left i.2,?_⟩
  rw [← hg,tendsto_map'_iff]
  exact hz.congr fun i => congrArg (point (v i)) (dite_eq_left i.2).symm

theorem restrict_filter {S : Set ι} (hS : S ∈ (U:Filter ι)) :
    ∃ g : Ultrafilter S, Filter.map ((↑) : S → ι) g = (U:Filter ι) := by
  refine ⟨U.comap Subtype.val_injective (by rwa [Subtype.range_val]),?_⟩
  rw [Ultrafilter.coe_comap]
  exact map_comap_of_mem (by rwa [Subtype.range_val])

/-- The windows of one site argument in the scaling limit. -/
structure Cast (t r δ : ℝ) (π : Point 2 → ℝ) (a : P → Point 2 → ℝ) (ψ : ℕ → Point 2 → ℝ) : Prop where
  near : r < t
  gap : 0 < δ
  continuous : Continuous π
  nonneg : 0 ≤ π
  nonzero : π ≠ 0
  inside : ∀ X, π X ≠ 0 → ‖X‖ ≤ r
  leg : ∀ p, Leg t (a p)
  mark : ∀ k X, π X ≠ 0 → Around r δ X (ψ k)
  bound : ∃ (M : ℝ) (L : ℕ), ∀ k, Bump (ψ k) M L

/-- The crossed mark of a window at the point X. -/
def crossMass (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (a ψ b : Point 2 → ℝ)
    (X : Point 2) : ℝ := (∫ y, ψ y*gaze ν U v ![a,b] crossLabels ![X,y])-
  (∫ y, ψ y*ringValue ν U v (y-X))*pairing ν (U:Filter ι) v a b

/-- The two arms of a window at the point X. -/
def bothMass (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (ψ b : Point 2 → ℝ)
    (X : Point 2) : ℝ := (∫ y, ψ y*∫ z, ψ z*gaze ν U v ![b,b] bothLabels ![X,y,z])-
  2*((∫ y, ψ y*ringValue ν U v (y-X))*∫ y, ψ y*legsValue ν U v b b y)

/-- Sites on a large set of indices which converge to a point in the range of the site window. -/
structure Seen {S : Set ι} (v : ι → ℕ) (r δ : ℝ) (ψ : ℕ → Point 2 → ℝ) (g : Ultrafilter S) {Λ : ι → Finset Site}
    (y : ∀ i : S, ↥(Λ i)) (X : Point 2) : Prop where
  range : ‖X‖ ≤ r
  mark : ∀ k, Around r δ X (ψ k)
  limit : Tendsto (fun i : S => point (v i) (y i).val) g (𝓝 X)

/-- A family of lattice stages for one cast. The masses at sites which converge to a point have the limits given by the
words of the scaling limit. -/
structure Hall (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (r δ : ℝ) (π : Point 2 → ℝ)
    (a : P → Point 2 → ℝ) (ψ : ℕ → Point 2 → ℝ) (Λ : ι → Finset Site) where
  A : Point 2 → ℝ
  M : ℝ
  L : ℕ
  B : ℝ
  free : IsFreeBoundaryState betaChi ν
  windows : Windows A π a ψ M L
  scale : 0 ≤ B
  S : Set ι
  g : Ultrafilter S
  push : Filter.map ((↑) : S → ι) g = (U:Filter ι)
  room : ∀ i : S, Room ν A π B (v i) (Λ i)
  regular : Site.Regular (fun i : S => stage free windows (room i)) (fun _ => B) (B*B) g
  mean : Tendsto (fun i => (∑ x : ↥(Λ i), π (point (v i) x.val))/((2:ℝ)^(v i))^3) U (𝓝 (∫ X, π X))
  wide : ∀ᶠ i in U, box (L*2^(v i)) ⊆ Λ i
  leg : ∀ (y : ∀ i : S, ↥(Λ i)) (X : Point 2), Seen v r δ ψ g y X → ∀ p, Tendsto (fun i =>
    (stage free windows (room i)).legMass (y i) ((stage free windows (room i)).leg p)) g
      (𝓝 (gaze ν U v (fun _ : Unit => a p) armLabel fun _ => X))
  arm : ∀ (y : ∀ i : S, ↥(Λ i)) (X : Point 2), Seen v r δ ψ g y X → ∀ p k, Tendsto (fun i =>
    (stage free windows (room i)).armMass (y i) ((stage free windows (room i)).mark k) ((stage free windows (room i)).leg p)) g
      (𝓝 ((∫ y, ψ k y*gaze ν U v (fun _ : Unit => a p) armLabels ![X,y])/2))
  pair : ∀ (y : ∀ i : S, ↥(Λ i)) (X : Point 2), Seen v r δ ψ g y X → ∀ p, Tendsto (fun i =>
    (stage free windows (room i)).legLeg (y i) ((stage free windows (room i)).leg p) ((stage free windows (room i)).leg p)) g
      (𝓝 (legsValue ν U v (a p) (a p) X/2))
  cross : ∀ (y : ∀ i : S, ↥(Λ i)) (X : Point 2), Seen v r δ ψ g y X → ∀ p k q, Tendsto (fun i =>
    (stage free windows (room i)).double (y i)*((stage free windows (room i)).linked (y i) ((stage free windows (room i)).leg p)
      ((stage free windows (room i)).mark k) ((stage free windows (room i)).leg q)/4)) g
        (𝓝 (crossMass ν U v (a p) (ψ k) (a q) X/4))
  both : ∀ (y : ∀ i : S, ↥(Λ i)) (X : Point 2), Seen v r δ ψ g y X → ∀ p k, Tendsto (fun i =>
    (stage free windows (room i)).double (y i)*(linkedArms (stage free windows (room i)) (y i)
      ((stage free windows (room i)).mark k) ((stage free windows (room i)).leg p)/16)) g
        (𝓝 (bothMass ν U v (ψ k) (a p) X/16))
  mixed : ∀ (y : ∀ i : S, ↥(Λ i)) (X : Point 2), Seen v r δ ψ g y X → ∀ k p q, Tendsto (fun i : S =>
    reading (Λ i) ν (v i) ![ψ k,a p,a q] mixedLabel (fun _ => y i)/Harmonic.norm ν (2^(v i)) (mixedLabel ∘ Sum.inr)) g
      (𝓝 (∫ y, ψ k y*gaze ν U v ![a p,a q] crossLabels ![X,y]))
  ring : ∀ (y : ∀ i : S, ↥(Λ i)) (X : Point 2), Seen v r δ ψ g y X → ∀ k, Tendsto (fun i : S =>
    reading (Λ i) ν (v i) (fun _ : Unit => ψ k) ringLabels (fun _ => y i)/Harmonic.norm ν (2^(v i)) (ringLabels ∘ Sum.inr)) g
      (𝓝 (∫ y, ψ k y*ringValue ν U v (y-X)))

/-- In all large boxes the lattice stages of a cast form a regular family with the limits of the scaling limit. -/
theorem furnish [Finite P] (W : World ν η U v) (C : Cast t r δ π a ψ) : ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site,
    (∀ᶠ i in U, Λ₀ i ⊆ Λ i) → Nonempty (Hall ν U v r δ π a ψ Λ) := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  have hν := W.joint.free
  have hv := W.joint.grows
  obtain ⟨X₀,hX₀⟩ : ∃ X, π X ≠ 0 := by
    by_contra! hn
    exact C.nonzero (funext hn)
  have hsupp : HasCompactSupport π := HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun X hX => by
    by_contra hn
    exact hX (mem_closedBall_zero_iff.mpr (C.inside X hn))
  -- common bounds of all windows
  obtain ⟨M₁,hM₁⟩ := C.continuous.bounded_above_of_compact_support hsupp
  obtain ⟨L₁,hL₁⟩ := exists_nat_ge r
  have hπB : Bump π M₁ L₁ := ⟨C.nonneg,fun X => (le_abs_self _).trans (hM₁ X),fun X hX => (C.inside X hX).trans hL₁⟩
  obtain ⟨M₂,L₂,hψB⟩ := C.bound
  choose M₃ L₃ hB₃ using fun p => (C.leg p).bump
  let A : Point 2 → ℝ := π+∑ p, a p
  have hA₀ : 0 ≤ ∑ p, a p := Finset.sum_nonneg fun p _ => (C.leg p).nonneg
  have hAc : Continuous A := by
    refine C.continuous.add ?_
    rw [show ∑ p, a p = fun X => ∑ p, a p X from funext fun X => Finset.sum_apply ..]
    exact continuous_finsetSum _ fun p _ => (C.leg p).continuous
  let L := max L₁ (max L₂ (∑ p, L₃ p))
  have hL (p : P) : L₃ p ≤ L := (Finset.single_le_sum (f := L₃) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
    ((le_max_right ..).trans (le_max_right ..))
  have hsum : Bump (∑ p, a p) (∑ p, M₃ p) L := Bump.sum Finset.univ fun p _ => (hB₃ p).enlarge le_rfl (hL p)
  have hAB : Bump A (M₁+∑ p, M₃ p) L := (hπB.enlarge le_rfl (le_max_left ..)).add hsum
  let M := max (M₁+∑ p, M₃ p) M₂
  have hw : Windows A π a ψ M L := by
    have h₁ := hπB.scale_nonneg
    have h₃ (p : P) := (hB₃ p).scale_nonneg
    have hs : 0 ≤ ∑ p, M₃ p := Finset.sum_nonneg fun p _ => h₃ p
    refine ⟨hAB.enlarge (le_max_left ..) le_rfl,hπB.enlarge ((le_add_of_nonneg_right hs).trans (le_max_left ..)) (le_max_left ..),
      fun p => (hB₃ p).enlarge ((Finset.single_le_sum (f := M₃) (fun p _ => h₃ p) (Finset.mem_univ p)).trans
        ((le_add_of_nonneg_left h₁).trans (le_max_left ..))) (hL p),
      fun k => (hψB k).enlarge (le_max_right ..) ((le_max_left ..).trans (le_max_right ..)),le_add_of_nonneg_right hA₀,
      fun p => (Finset.single_le_sum (f := a) (fun p _ => (C.leg p).nonneg) (Finset.mem_univ p)).trans
        (le_add_of_nonneg_left C.nonneg)⟩
  have hAz : A ≠ 0 := fun h => by
    have h₁ : A X₀ = 0 := congrFun h X₀
    have h₂ : π X₀ ≤ A X₀ := le_add_of_nonneg_right (hA₀ X₀)
    exact hX₀ (le_antisymm (h₂.trans_eq h₁) (C.nonneg X₀))
  have hI : 0 < ∫ X, π X := C.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp C.nonneg hX₀
  have hap (k : ℕ) : Apart (fun j : Bool => cond j π (ψ k)) δ := fun j j' hj X Y hX hY => by
    cases j <;> cases j'
    · exact absurd rfl hj
    · exact (C.mark k Y hY).away X hX
    · rw [dist_comm]; exact (C.mark k X hX).away Y hY
    · exact absurd rfl hj
  -- the boxes
  choose Λ₁ h₁ using fun p => reading_boxes (U := U) hν hv (fun _ : Unit => hw.leg p) armLabel (L+1)
  choose Λ₂ h₂ using fun p => reading_boxes (U := U) hν hv (p := ![a p,a p]) (fun k => by
    fin_cases k <;> exact hw.leg p) crossLabel (L+1)
  choose Λ₃ h₃ using fun q : ℕ × P => reading_boxes (U := U) hν hv (p := ![ψ q.1,a q.2]) (fun k => by
    fin_cases k; exacts [hw.mark q.1,hw.leg q.2]) sideLabels (L+1)
  choose Λ₄ h₄ using fun q : ℕ × P × P => reading_boxes (U := U) hν hv (p := ![ψ q.1,a q.2.1,a q.2.2]) (fun k => by
    fin_cases k; exacts [hw.mark q.1,hw.leg q.2.1,hw.leg q.2.2]) mixedLabel (L+1)
  choose Λ₅ h₅ using fun k => reading_boxes (U := U) hν hv (fun _ : Unit => hw.mark k) ringLabels (L+1)
  choose Λ₆ h₆ using fun q : ℕ × P => reading_boxes (U := U) hν hv (p := ![ψ q.1,ψ q.1,a q.2,a q.2]) (fun k => by
    fin_cases k; exacts [hw.mark q.1,hw.mark q.1,hw.leg q.2,hw.leg q.2]) tripleLabel (L+1)
  choose Λ₇ h₇ using fun q : ℕ × P => free_boxes (U := U) hν hv (p := ![ψ q.1,a q.2,a q.2]) (fun k => by
    fin_cases k; exacts [hw.mark q.1,hw.leg q.2,hw.leg q.2]) headLabels
      (full_head W (C.mark q.1 X₀ hX₀) (C.leg q.2) C.near).1
  choose Λ₈ h₈ using fun q : P × P => pairing_boxes W.joint W.pos.le (C.leg q.1).continuous (C.leg q.2).continuous
    (hw.leg q.1) (hw.leg q.2)
  choose Λ' h' using fun k => supply_on W.joint hscope hindex W.pos W.small hAc hAz hw.base (fun j : Bool =>
    (Bool.rec (hw.mark k) hw.site j : Bump (cond j π (ψ k)) M L)) C.gap (hap k)
  obtain ⟨Ω₁,g₁⟩ := common_boxes hv Λ₁
  obtain ⟨Ω₂,g₂⟩ := common_boxes hv Λ₂
  obtain ⟨Ω₃,g₃⟩ := common_boxes hv Λ₃
  obtain ⟨Ω₄,g₄⟩ := common_boxes hv Λ₄
  obtain ⟨Ω₅,g₅⟩ := common_boxes hv Λ₅
  obtain ⟨Ω₆,g₆⟩ := common_boxes hv Λ₆
  obtain ⟨Ω₇,g₇⟩ := common_boxes hv Λ₇
  obtain ⟨Ω₈,g₈⟩ := common_boxes hv Λ₈
  obtain ⟨Ω',g'⟩ := common_boxes hv Λ'
  let Ω : Fin 10 → ι → Finset Site := ![Ω₁,Ω₂,Ω₃,Ω₄,Ω₅,Ω₆,Ω₇,Ω₈,fun i => box (L*2^(v i)),Ω']
  refine ⟨fun i => Finset.univ.biUnion fun j => Ω j i,fun Λ hΛ => ?_⟩
  have hΩ (j : Fin 10) : ∀ᶠ i in U, Ω j i ⊆ Λ i := hΛ.mono fun i hi =>
    (Finset.subset_biUnion_of_mem (fun j => Ω j i) (Finset.mem_univ j)).trans hi
  have in₁ (p) := ((g₁ p).and (hΩ 0)).mono fun i hi => hi.1.trans hi.2
  have in₂ (p) := ((g₂ p).and (hΩ 1)).mono fun i hi => hi.1.trans hi.2
  have in₃ (q) := ((g₃ q).and (hΩ 2)).mono fun i hi => hi.1.trans hi.2
  have in₄ (q) := ((g₄ q).and (hΩ 3)).mono fun i hi => hi.1.trans hi.2
  have in₅ (q) := ((g₅ q).and (hΩ 4)).mono fun i hi => hi.1.trans hi.2
  have in₆ (q) := ((g₆ q).and (hΩ 5)).mono fun i hi => hi.1.trans hi.2
  have in₇ (q) := ((g₇ q).and (hΩ 6)).mono fun i hi => hi.1.trans hi.2
  have in₈ (q) := ((g₈ q).and (hΩ 7)).mono fun i hi => hi.1.trans hi.2
  have h₉ := sum_limit (U := U) hv C.continuous hw.site (hΩ 8)
  have in₀ (k) := ((g' k).and (hΩ 9)).mono fun i hi => hi.1.trans hi.2
  obtain ⟨_,hpos,hlim⟩ := h' 0 Λ (in₀ 0)
  let Q := pairing ν (U:Filter ι) v A A
  have hQ : 0 ≤ Q := ge_of_tendsto hlim (hpos.mono fun _ h => h.le)
  let B := max (Q+1) (2/∫ X, π X)
  have hB : 0 ≤ B := le_max_of_le_left (by positivity)
  let S : Set ι := {i | Room ν A π B (v i) (Λ i)}
  have hS : S ∈ (U:Filter ι) := by
    have hQB : Q < B^2 := by
      have h₁ : Q+1 ≤ B := le_max_left ..
      nlinarith only [h₁,hQ]
    filter_upwards [hpos,hlim.eventually (gt_mem_nhds hQB),h₉.eventually (lt_mem_nhds (half_lt_self hI))]
      with i h₁ h₂ h₃
    refine ⟨h₁,h₂.le,?_⟩
    have hp : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
    rw [lt_div_iff₀ hp] at h₃
    have h₄ : 2/(∫ X, π X) ≤ B := le_max_right ..
    have h₅ : 0 ≤ ∑ x : ↥(Λ i), π (point (v i) x.val) := Finset.sum_nonneg fun x _ => C.nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₄ h₅)
    rw [div_mul_eq_mul_div,le_div_iff₀ hI]
    linarith only [h₃]
  obtain ⟨g,hg⟩ := restrict_filter hS
  have hm : Tendsto ((↑) : S → ι) g U := by rw [← hg]; exact tendsto_map
  have hreg := stage_regular (U := g) (v := fun i : S => v i) (Λ := fun i : S => Λ i) hν hw hB (fun i => i.2)
    fun k => Sequence.along (h' k Λ (in₀ k)).1 hm
  have hδ := C.gap
  have hr := C.near
  have n₁ (i : S) : Harmonic.norm ν (2^(v i)) (mixedLabel ∘ Sum.inr) = Qualification.amplitude ν (2^(v i)) := by
    simp [Harmonic.norm,Harmonic.scale,mixedLabel,Harmonic.Label.unit]
  have n₂ (i : S) : Harmonic.norm ν (2^(v i)) (ringLabels ∘ Sum.inr) = Qualification.amplitude ν (2^(v i)) := by
    simp [Harmonic.norm,Harmonic.scale,ringLabels,Harmonic.Label.unit]
  have n₃ (i : S) : Harmonic.norm ν (2^(v i)) (tripleLabel ∘ Sum.inr) = Qualification.amplitude ν (2^(v i)) := by
    simp [Harmonic.norm,Harmonic.scale,tripleLabel,Harmonic.Label.unit]
  have key (y : ∀ i : S, ↥(Λ i)) (X : Point 2) (hs : Seen v r δ ψ g y X) : (∀ᶠ i : S in (g : Filter S), (y i).val ∈ box ((L+1)*2^(v i))) ∧
      ∃ w : ι → Site, (∀ i : S, w i = y i) ∧ Tendsto (fun i => point (v i) (w i)) U (𝓝 X) := by
    refine ⟨?_,extend_sites hg (fun i : S => (y i).val) hs.limit⟩
    have h₁ : ‖X‖ < (L:ℝ)+1 := by
      have : (L₁:ℝ) ≤ L := by exact_mod_cast le_max_left ..
      linarith only [hs.range,hL₁,this]
    filter_upwards [hs.limit.norm.eventually (gt_mem_nhds h₁)] with i hi
    exact in_box (by push_cast; exact hi.le)
  have pull {y : ∀ i : S, ↥(Λ i)} {w : ι → Site} (hwy : ∀ i : S, w i = y i) {κ : Type} [Fintype κ] {p : κ → Point 2 → ℝ} {q : κ ⊕ Unit → Harmonic.Label} {c : ℝ}
      (h : Tendsto (fun i => smear ν (v i) p q fun _ => w i) U (𝓝 c)) :
      Tendsto (fun i : S => smear ν (v i) p q fun _ => (y i).val) g (𝓝 c) :=
    (h.comp hm).congr fun i => by rw [Function.comp_apply,hwy]
  refine ⟨⟨A,M,L,B,hν,hw,hB,S,g,hg,fun i => i.2,hreg,h₉,hΩ 8,fun y X hs p => ?_,fun y X hs p k => ?_,fun y X hs p => ?_,
    fun y X hs p k q => ?_,fun y X hs p k => ?_,fun y X hs k p q => ?_,fun y X hs k => ?_⟩⟩ <;>
    obtain ⟨hbox,w,hwy,hw'⟩ := key y X hs <;> have hXr := hs.range <;> have hXt := hXr.trans_lt C.near <;> have hmark := hs.mark
  · exact (h₁ p Λ (in₁ p) S g _ hm y hbox _ (pull hwy ((good_leg W (C.leg p)).limit (fun _ => X)
      (spots_one hXt) (fun i _ => w i) fun _ => hw'))).congr fun i => (read_leg hν hw i.2 (y i) p).symm
  · exact ((h₃ (k,p) Λ (in₃ (k,p)) S g _ hm y hbox _ (pull hwy (full_side W (hmark k) (C.leg p) hδ hr hXr hw'))).div_const
      2).congr fun i => (read_side hν hw i.2 (y i) k p).symm
  · exact ((h₂ p Λ (in₂ p) S g _ hm y hbox _ (pull hwy ((good_legs W (C.leg p) (C.leg p)).limit (fun _ => X)
      (spots_one hXt) (fun i _ => w i) fun _ => hw'))).div_const 2).congr fun i => (read_pair hν hw i.2 (y i) p).symm
  · have v₄ := h₄ (k,p,q) Λ (in₄ (k,p,q)) S g _ hm y hbox _ (pull hwy (full_mixed W (hmark k) (C.leg p) (C.leg q) hδ hr hXr hw').1)
    have v₅ := h₅ k Λ (in₅ k) S g _ hm y hbox _ (pull hwy (full_ring W (hmark k) hδ hw'))
    have v₈ := (h₈ (p,q) Λ (in₈ (p,q))).comp hm
    refine ((v₄.sub (v₅.mul v₈)).div_const 4).congr fun i => ?_
    have e : (stage hν hw i.2).linked (y i) ((stage hν hw i.2).leg p) ((stage hν hw i.2).mark k) ((stage hν hw i.2).leg q) =
        reading (Λ i) ν (v i) ![ψ k,a p,a q] mixedLabel (fun _ => y i)-
          reading (Λ i) ν (v i) (fun _ : Unit => ψ k) ringLabels (fun _ => y i)*legBox (Λ i) ν (v i) (a p) (a q) := by
      exact congrArg₂ (·-·) (read_mixed hν hw i.2 (y i) k p q)
        (congrArg₂ (·*·) (read_ring hν hw i.2 (y i) k) (read_free hν hw i.2 p q))
    change _ = (Qualification.amplitude ν (2^(v i)))⁻¹*((stage hν hw i.2).linked (y i) _ _ _/4)
    rw [e,n₁,n₂]
    simp only [Function.comp_apply]
    ring
  · have v₅ := h₅ k Λ (in₅ k) S g _ hm y hbox _ (pull hwy (full_ring W (hmark k) hδ hw'))
    have v₆ := h₆ (k,p) Λ (in₆ (k,p)) S g _ hm y hbox _ (pull hwy (full_triple W (hmark k) (C.leg p) hδ hr hw').1)
    have v₇ := (h₇ (k,p) Λ (in₇ (k,p))).comp hm
    refine ((v₆.sub ((v₅.mul v₇).const_mul 2)).div_const 16).congr fun i => ?_
    have e : linkedArms (stage hν hw i.2) (y i) ((stage hν hw i.2).mark k) ((stage hν hw i.2).leg p) =
        reading (Λ i) ν (v i) ![ψ k,ψ k,a p,a p] tripleLabel (fun _ => y i)-
          2*(reading (Λ i) ν (v i) (fun _ : Unit => ψ k) ringLabels (fun _ => y i)*
            reading (Λ i) ν (v i) ![ψ k,a p,a p] headLabels Empty.elim) := by
      exact congrArg₂ (·-·) (read_triple hν hw i.2 (y i) k p)
        (congrArg (2*·) (congrArg₂ (·*·) (read_ring hν hw i.2 (y i) k) (read_head hν hw i.2 k p)))
    change _ = (Qualification.amplitude ν (2^(v i)))⁻¹*(linkedArms (stage hν hw i.2) (y i) _ _/16)
    rw [e,n₃,n₂]
    simp only [Function.comp_apply]
    ring
  · exact h₄ (k,p,q) Λ (in₄ (k,p,q)) S g _ hm y hbox _ (pull hwy (full_mixed W (hmark k) (C.leg p) (C.leg q) hδ hr hXr hw').1)
  · exact h₅ k Λ (in₅ k) S g _ hm y hbox _ (pull hwy (full_ring W (hmark k) hδ hw'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
