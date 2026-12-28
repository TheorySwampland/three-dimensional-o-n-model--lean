module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling

/-! A single solution of the original signed equations with convergent fixed columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Filter Meet Meet.Green Meet.Resolvent Meet.Posterior Meet.Trajectory Meet.Coupling
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {b : Base ι E F}

variable {X S U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ι → ℕ} {m : F →L[ℝ] ℝ} {u : F}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {D : F →L[ℝ] X} {δ a : ι → ℝ} {ρ K : ℝ}
    {P : E →L[ℝ] X} {T : Potential S U A P ρ K}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}

theorem growing (ha : PositiveScale l a) (hn : Large l a n) : Tendsto n l atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [ha.large,hn j] with s h₁ h₂
  exact le_trans (Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg j) h₁).trans
    (lower_depth a j s))) h₂

/-- One expansion simultaneously carries the actual Taylor comparisons,
the signed mass constraint and every fixed-column limit. -/
structure Response (l : Filter ι) (n : ι → ℕ) (b : Base ι E F)
    (m : F →L[ℝ] ℝ) (D : F →L[ℝ] X)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))) : Prop where
  growth : Growth l (fun s => layer (r s))
  tangent : Mass.Tangent m l n r
  zero : ∀ s, r s 0 = 0
  pin : ∀ k v, ∀ᶠ s in l, D (r s k v 0).2 = FormalMultilinearSeries.id ℝ X 0 k v
  center : ∀ y : ι → X, ∀ k : ℕ, 1 ≤ k → ∀ᶠ s in l, D (jet r k y s 0).2 = y s
  limit : ∀ k v j, ∃ x, Tendsto (fun s => r s k v j) l (𝓝 x)
  equation : ∀ i : ℤ, ∀ᶠ s in l, ∀ k v,
    observation (b.currentRow s) (b.nextRow s) i (r s k v) =
      (b.nonlinear s i).comp (adjacent (r s) i) k v
  trajectory : ∀ (a : ι → ℝ) (y : ι → X) (v : ι → ℤ → E) (p : ι → ℤ → F),
    PositiveScale l a → Large l a n → (∀ᶠ s in l, ‖y s‖ ≤ a s) →
    b.Visit D l a y v p → (∀ i : Position l a, ∀ᶠ s in l, m (p s (i.val s)) = 1) →
    b.Along l a r y v p

theorem generate [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ X] [CompleteSpace X]
    [l.NeBot] (h : SplitRight T) (hρ : 0 < ρ) (hm : Mass b m) (hu : m u = 1)
    (hC : ‖C.comp (remove m u)‖ < 1) (hD : Separates T.anchor B (C.comp (remove m u)) D)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove m u) - (baseline (b.posterior s i)).comp (remove m u)‖ +
        (‖A-first (b.forward s i)‖ + ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l b.law) (hT : Growth l b.forward) (hU : Growth l b.posterior)
    (hn : Tendsto n l atTop) (hv : Variations l b) :
    ∃ r, Response l n b m D r := by
  obtain ⟨e,γ,hγ,_,K',hK,hL,T',hh,hD'⟩ := Coupling.build h hρ hC hD
  have hc : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) (current A B)
      (nextLayer E (C.comp (remove m u))) (b.currentRow s) (restricted b m u s) (δ s) :=
    he.mono fun _ hs => ⟨hs.1,Coupling.close hs.2⟩
  obtain ⟨W,hW⟩ := Trajectory.inverse hh.modes hγ hK.le hd hc
  obtain ⟨W',hw⟩ := Posterior.detector (D := reading E D) hW hh.fixed hD' hd hc
  have hg := b.growth hQ hT hU
  refine ⟨response W' n b.nonlinear,hw.growth hg b.one,hm.tangent hu hw,
    response_zero b.zero W' n,?_,fun y _ hk => hw.center b.one y hk,?_,?_,?_⟩
  · intro k v
    filter_upwards [hw.solves] with s hs
    rw [response_eq b.one]
    exact (hs _).1
  · exact fixed hh.modes (D := reading E D) hD' hγ hK.le hn hd hc hw hg hv.nonlinear b.one
  · intro i
    filter_upwards [hw.step b.one,hm.tangent hu hw,hn.eventually_ge_atTop i.natAbs,
      hn.eventually_ge_atTop (i+1).natAbs] with s hs ht hi hj
    intro k v
    exact (Mass.restore (ht _ hj k v) u).trans (hs _ hi _ _)
  intro a y v p
  exact Coupling.along (M := T'.mode) (a := a) (y := y) (v := v) (p := p)
    hw hm hu hD' hK hL hd hc hg hU

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
