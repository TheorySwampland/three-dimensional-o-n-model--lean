module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Hall

/-! The site argument for continuous windows in the common scaling limit. In every window for the site there is a point at which the limits of all masses satisfy the composite inequality and are given by the words of the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (Numbers Attains)
open scoped Topology
variable {P ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π : Point 2 → ℝ} {a : P → Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {Λ : ι → Finset Site}

/-- The stage of a hall at one index. -/
abbrev Hall.stage (H : Hall ν U v r δ π a ψ Λ) (i : H.S) : Site.Place P := Local.stage H.free H.windows (H.room i)

theorem Cast.closed (C : Cast t r δ π a ψ) {X : Point 2} (hX : X ∈ closure (Function.support π)) : ‖X‖ ≤ r :=
  mem_closedBall_zero_iff.mp (closure_minimal (fun Y hY => mem_closedBall_zero_iff.mpr (C.inside Y hY))
    Metric.isClosed_closedBall hX)

theorem Cast.mark_closed (C : Cast t r δ π a ψ) {X : Point 2} (hX : X ∈ closure (Function.support π)) (k : ℕ) :
    Around r δ X (ψ k) := by
  obtain ⟨X₀,hX₀⟩ : (Function.support π).Nonempty := closure_nonempty_iff.mp ⟨X,hX⟩
  have h₀ := C.mark k X₀ hX₀
  exact ⟨h₀.continuous,h₀.nonneg,h₀.inside,fun Y hY => closure_minimal (s := Function.support π) (t := {X | δ ≤ dist Y X})
    (fun Z hZ => (C.mark k Z hZ).away Y hY) (isClosed_le continuous_const (by fun_prop)) hX⟩

/-- Points in the closure of the site window are seen by all sites which converge to them. -/
theorem Cast.seen (C : Cast t r δ π a ψ) {S : Set ι} {g : Ultrafilter S} {y : ∀ i : S, ↥(Λ i)} {X : Point 2}
    (hX : X ∈ closure (Function.support π)) (hy : Tendsto (fun i : S => point (v i) (y i).val) g (𝓝 X)) :
    Seen v r δ ψ g y X := by
  exact ⟨C.closed hX,C.mark_closed hX,hy⟩

/-- The numbers of one site are the words of the scaling limit at the point X. -/
structure Matches (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (a : P → Point 2 → ℝ)
    (ψ : ℕ → Point 2 → ℝ) (X : Point 2) (N : Numbers P) : Prop where
  leg : ∀ p, N.leg p = gaze ν U v (fun _ : Unit => a p) armLabel fun _ => X
  arm : ∀ p k, N.arm p k = (∫ y, ψ k y*gaze ν U v (fun _ : Unit => a p) armLabels ![X,y])/2
  pair : ∀ p, N.pair p p = legsValue ν U v (a p) (a p) X/2
  cross : ∀ p k q, N.cross p k q = crossMass ν U v (a p) (ψ k) (a q) X/4
  arms : ∀ p k, N.arms p p k k = bothMass ν U v (ψ k) (a p) X/16
  leg_add : ∀ p p' q, a q = a p+a p' → ∀ s k l, N.arms q s k l = N.arms p s k l+N.arms p' s k l
  mark_add : ∀ k k' l, ψ l = ψ k+ψ k' → ∀ p q m, N.arms p q l m = N.arms p q k m+N.arms p q k' m

theorem weigh_plus {I : Type} [Fintype I] (a b F : I → ℝ) : Site.weigh (a+b) F = Site.weigh a F+Site.weigh b F := by
  simp only [Site.weigh,Pi.add_apply,add_mul,Finset.sum_add_distrib]

/-- The site argument in the scaling limit. -/
theorem argue [Finite P] (W : World ν η U v) (C : Cast t r δ π a ψ) : ∃ (X : Point 2) (N : Numbers P),
    X ∈ closure (Function.support π) ∧ N.Symmetric ∧ N.Composite ∧ Matches ν U v a ψ X N := by
  obtain ⟨Λ,hΛ⟩ := furnish W C
  obtain ⟨H⟩ := hΛ Λ (.of_forall fun _ => subset_rfl)
  obtain ⟨x,hx₀,hquiet⟩ := H.regular.quiet
  obtain ⟨N,hN⟩ := H.regular.attains hquiet
  let y : ∀ i : H.S, ↥(Λ i) := x
  have hy (i : H.S) : π (point (v i) (y i).val) ≠ 0 := fun h => by
    have := hx₀ i
    change 0 < π (point (v i) (y i).val)/_ at this
    rw [h,zero_div] at this
    exact lt_irrefl _ this
  obtain ⟨X,_,hX⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall (0:Point 2) r)
    (H.g.map fun i : H.S => point (v i) (y i).val) (Filter.mem_map.mpr (univ_mem' fun i : H.S =>
      mem_closedBall_zero_iff.mpr (C.inside _ (hy i))))
  have hX' : Tendsto (fun i : H.S => point (v i) (y i).val) H.g (𝓝 X) := hX
  have hXc : X ∈ closure (Function.support π) := mem_closure_of_tendsto hX' (.of_forall hy)
  have hs := C.seen hXc hX'
  refine ⟨X,N,hXc,hN.symmetric,H.regular.composite hquiet hN,⟨fun p => tendsto_nhds_unique (hN.leg p) (H.leg y X hs p),
    fun p k => tendsto_nhds_unique (hN.arm p k) (H.arm y X hs p k),fun p => tendsto_nhds_unique (hN.pair p p) (H.pair y X hs p),
    fun p k q => tendsto_nhds_unique (H.regular.linked_limit hquiet hN p k q) (H.cross y X hs p k q),
    fun p k => ?_,fun p p' q hq s k l => ?_,fun k k' l hl p q m => ?_⟩⟩
  · obtain ⟨n,c,hwi⟩ := H.regular.within {p} {p} {k} (t := 1) (t' := 1) (s := 1) zero_le_one zero_le_one zero_le_one
    have hc {K I : Type} (a : K → I → ℝ) (j : K) : Site.comb {j} 1 a = a j := by simp [Site.comb]
    simp only [hc] at hwi
    have hwi' : Site.Within H.stage n c (fun _ => 0) (fun i => (H.stage i).mark k) fun i => (H.stage i).leg p :=
      ⟨hwi.one,fun _ => le_rfl,hwi.ψ_nonneg,hwi.b_nonneg,
        fun i => smul_nonneg (zero_le_one.trans hwi.one) (H.stage i).ordinary,hwi.ψ_le,hwi.b_le⟩
    have h₁ := (hN.arms p p k k).sub (arms_quiet hquiet hwi')
    rw [sub_zero] at h₁
    exact tendsto_nhds_unique h₁ ((H.both y X hs p k).congr fun i => (sub_sub_cancel ..).symm)
  · refine tendsto_nhds_unique (hN.arms q s k l) (((hN.arms p s k l).add (hN.arms p' s k l)).congr fun i => ?_)
    have e : (H.stage i).leg q = (H.stage i).leg p+(H.stage i).leg p' := funext fun z => by
      change a q (point (v i) z.val)/_ = a p _/_+a p' _/_
      rw [hq,Pi.add_apply,add_div]
    simp only [Site.Place.armArm,e,weigh_plus]
    simp only [Site.weigh,mul_add,Finset.sum_add_distrib]
  · refine tendsto_nhds_unique (hN.arms p q l m) (((hN.arms p q k m).add (hN.arms p q k' m)).congr fun i => ?_)
    have e : (H.stage i).mark l = (H.stage i).mark k+(H.stage i).mark k' := funext fun z => by
      change ψ l (point (v i) z.val)/_ = ψ k _/_+ψ k' _/_
      rw [hl,Pi.add_apply,add_div]
    simp only [Site.Place.armArm,e,weigh_plus,mul_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
