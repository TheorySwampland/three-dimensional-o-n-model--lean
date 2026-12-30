module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Aligned

/-! Repeated visits use one fixed terminal lookup. Its signed marker
symmetry and its global match restore the next step's input condition. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single

open Critical Filter MeasureTheory
open Recovery.Letter Recovery.Letter.Restart Recovery.Layer.Match Recovery.Layer.Band
open Recovery.Layer.Band.Tree (one combine extent)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable {ν : State} {A I J : Type} [Fintype A] [Fintype J]
    {ψ : RealTest} {e : Tag.Gain} {s₀ s₁ : ℝ}

section Visit

variable {f : I → RealTest} {g : J → RealTest} {R : Tag.Vector I → Law A}
    {hR : ∀ a, Continuous fun x => (R x).mass a}
    {U : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)}
    {freq z t η δ : ℝ} {m L M : ℕ}

omit [Fintype J] in
private theorem next {P : Sensor (A × Tag.Bits) 0 L} {Q : Sensor (A × Tag.Bits) 0 M}
    (h : Tag.Match ν η (one P m (Lookup.update ψ f g m z U)).output
      (Tag.ideal ν ψ f R hR e freq (combine m L)))
    (hm : M = combine m L)
    (hq : ∀ σ, Q.read σ = Tree.push (Lookup.update ψ f g m z U) (P.read σ)) :
    Tag.Match ν η Q (Tag.ideal ν ψ f R hR e freq M) := by
  subst M
  have he : Q = (one P m (Lookup.update ψ f g m z U)).output := by
    cases Q
    congr 1
    exact funext hq
  rw [he]
  exact h

theorem visit (h : Passes ν ψ f R hR e freq g m z t η δ s₀ s₁ U) (hb : Balanced U)
    (hη : 0 ≤ η) (hδ : η ≤ δ) (n : ℕ)
    (hv : ∀ k ≤ n, Tag.Ready ν s₀ s₁ g m z t ((combine m)^[k] L)) :
    Tag.Match ν η (Tree.iterate (Lookup.update ψ f g m z U)
      (Tag.ideal ν ψ f R hR e freq L) n).output
      (Tag.ideal ν ψ f R hR e freq (combine (extent m n) L)) := by
  let P := Tag.ideal ν ψ f R hR e freq L
  let K := Lookup.update ψ f g m z U
  induction n with
  | zero => exact (h (hv 0 le_rfl) (Tag.ideal_marked ν ψ f R hR e freq L (hη.trans hδ))).1
  | succ n ih =>
    have hq := Lookup.aligned ψ f g m z hb (P := P) (Tag.ideal_calibrated ν ψ f R hR e freq L).aligned n
    have hy := ih (fun k hk => hv k (Nat.le_succ_of_le hk))
    have ha := (Tag.ideal_calibrated ν ψ f R hR e freq _).marked hq ((hy.global 0).trans hδ)
    have hg : Tag.Ready ν s₀ s₁ g m z t (combine (extent m n) L) := by
      rw [Tag.extent_eq]
      exact hv (n+1) le_rfl
    refine next (h hg ha).1 (Tree.combine_assoc ..) (fun σ => ?_)
    change (Tree.iterate K P (n+1)).output.read σ = Tree.push K ((Tree.iterate K P n).output.read σ)
    rw [Tree.iterate_read,Tree.iterate_read,Function.iterate_succ_apply' _ (n+1)]

end Visit

variable [MeasurableSpace A] {q r : ℕ} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {ε d Δ α C K B D : ℝ}

theorem precise (h : Tag.Fits ν ε f R e d) (hr : Rates ν K B D) (ha : Growth ν α C)
    (ht : Current.BoundedTwist) (hp : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (hΔ : Δ < 3/4) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∀ τ T : ℝ, 0 < τ → 0 < T → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧
    ∀ {J : Type} [Fintype J] (g : J → RealTest), ∃ H > (0:ℝ), ∃ ξ > (0:ℝ),
    ∀ (U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) {L : ℝ},
      Draw.Stable U L → Balanced U →
      (∀ x, ‖x‖ ≤ H → ∀ a, |(U x).mass a -
        (Normalize.table J t (Tag.channel e R freq) x).mass a| ≤ ξ) →
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ {l : Filter ℕ}, (∀ k : ℕ, ∀ᶠ L in l, Tag.Ready ν s₀ s₁ g m z t ((combine m)^[k] L)) →
      ∀ n : ℕ, ∀ᶠ L in l,
        Tag.Match ν (min d τ) (Tree.iterate (Lookup.update ψ f g m z U)
          (Tag.ideal ν ψ f R h.continuous e freq L) n).output
          (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L)) := by
  obtain ⟨freq₀,h₀,hu⟩ := prepare hr ha ht hp hn hs₀ hs₁ hΔ e
  refine ⟨freq₀,h₀,?_⟩
  intro freq hf hf' τ T hτ hT
  obtain ⟨t,ht₀,ht₁,ht₂,η,δ,hη,hδ,hmin,hq⟩ := hu freq hf hf' h τ T hτ hT
  refine ⟨t,ht₀,ht₁,ht₂,?_⟩
  intro J _ g
  obtain ⟨H,hH,ξ,hξ,hh⟩ := hq g
  refine ⟨H,hH,ξ,hξ,?_⟩
  intro U L hU hb hx
  filter_upwards [hh U hU hx] with m hm
  intro z l hg n
  filter_upwards [Filter.eventually_all.mpr (fun k : Fin (n+1) => hg k)] with L' hl
  exact (visit hm hb hη.le hδ n (fun k hk => hl ⟨k,Nat.lt_succ_of_le hk⟩)).mono hmin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single
