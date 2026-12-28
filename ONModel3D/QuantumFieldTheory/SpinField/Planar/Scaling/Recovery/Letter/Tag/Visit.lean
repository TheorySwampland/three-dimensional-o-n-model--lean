module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Stair

/-! A finite visit needs no simultaneous limiting argument over
its intermediate letters. The full-state estimate at one step
controls the magnetic marker at the next, while the local estimate
at the last step controls the required posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory Filter Critical Layer.Match Layer.Band
open Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] {m L M : ℕ}
    {ν : ProbabilityMeasure Ω} {ψ : RealTest} {f : I → RealTest} {g : J → RealTest}
    {R : Vector I → Law A} (hR : ∀ a, Continuous fun x => (R x).mass a)
    {e : Gain} {freq z t η δ : ℝ} {G : ℕ → Prop}

structure Match (ν : ProbabilityMeasure Ω) (η : ℝ) {A : Type} [Fintype A] {L : ℕ}
    (P Q : Sensor A 0 L) : Prop where
  global : ∀ i, (∫ σ, P.distance Q i σ ∂ν.toMeasure) ≤ η
  localAll : ∀ V, P.Close Q V η

def Passes (ν : ProbabilityMeasure Ω) (ψ : RealTest) (f : I → RealTest)
    (R : Vector I → Law A) (hR : ∀ a, Continuous fun x => (R x).mass a)
    (e : Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t η δ : ℝ) (G : ℕ → Prop) : Prop :=
  ∀ {L : ℕ} {P : Sensor (A × Bits) 0 L}, G L →
    Stair.Marked ν ψ e.val freq δ P mark (average P) →
    Match ν η (Tree.one P m (update ψ f R e freq g m z t)).output
      (ideal ν ψ f R hR e freq (combine m L))

theorem extent_eq (m L n : ℕ) : combine (extent m n) L = (combine m)^[n+1] L := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extent,Tree.combine_assoc,ih,Function.iterate_succ_apply' _ (n+1)]

private theorem apply_step
    (h : Passes ν ψ f R hR e freq g m z t η δ G)
    {P : Sensor (A × Bits) 0 L} {Q : Sensor (A × Bits) 0 M}
    (hg : G L) (hp : Stair.Marked ν ψ e.val freq δ P mark (average P))
    (hm : M = combine m L)
    (hq : ∀ σ, Q.read σ = Tree.push (update ψ f R e freq g m z t) (P.read σ)) :
    Match ν η Q (ideal ν ψ f R hR e freq M) := by
  subst M
  have he : Q = (Tree.one P m (update ψ f R e freq g m z t)).output := by
    cases Q
    congr 1
    exact funext hq
  rw [he]
  exact h hg hp

theorem Passes.visit (h : Passes ν ψ f R hR e freq g m z t η δ G)
    (hη : 0 ≤ η) (hd : η ≤ δ) (n : ℕ) (hv : ∀ k ≤ n, G ((combine m)^[k] L)) :
    Match ν η (Tree.iterate (update ψ f R e freq g m z t)
      (ideal ν ψ f R hR e freq L) n).output
      (ideal ν ψ f R hR e freq (combine (extent m n) L)) := by
  induction n with
  | zero => exact h (hv 0 le_rfl) (ideal_marked ν ψ f R hR e freq L (hη.trans hd))
  | succ n ih =>
    let P := ideal ν ψ f R hR e freq L
    let K := update ψ f R e freq g m z t
    let Q := (Tree.iterate K P n).output
    have hp : Aligned L P.read := (ideal_calibrated ν ψ f R hR e freq L).aligned
    have hq : Aligned (combine (extent m n) L) Q.read :=
      hp.updated ψ f R e freq g m z t n
    have hl := ih (fun k hk => hv k (Nat.le_succ_of_le hk))
    have ha := (ideal_calibrated ν ψ f R hR e freq _).marked hq ((hl.global 0).trans hd)
    have hg : G (combine (extent m n) L) := by rw [extent_eq]; exact hv (n+1) le_rfl
    refine apply_step hR h hg ha (Tree.combine_assoc _ _ _) (fun σ => ?_)
    change (Tree.iterate K P (n+1)).output.read σ = Tree.push K ((Tree.iterate K P n).output.read σ)
    rw [Tree.iterate_read,Tree.iterate_read,Function.iterate_succ_apply' _ (n+1)]

theorem Passes.eventually (h : Passes ν ψ f R hR e freq g m z t η δ G)
    (hη : 0 ≤ η) (hd : η ≤ δ) {l : Filter ℕ}
    (hg : ∀ k : ℕ, ∀ᶠ L in l, G ((combine m)^[k] L)) (n : ℕ) :
    ∀ᶠ L in l, Match ν η (Tree.iterate (update ψ f R e freq g m z t)
      (ideal ν ψ f R hR e freq L) n).output
      (ideal ν ψ f R hR e freq (combine (extent m n) L)) := by
  filter_upwards [Filter.eventually_all.mpr (fun k : Fin (n+1) => hg k)] with L hl
  exact h.visit hR hη hd n (fun k hk => hl ⟨k,Nat.lt_succ_of_le hk⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
