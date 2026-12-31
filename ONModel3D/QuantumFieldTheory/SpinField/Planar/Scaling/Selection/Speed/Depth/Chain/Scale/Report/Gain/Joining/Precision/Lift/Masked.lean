module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Channel

/-! Provide the selected child words to a parent law. Any
zero-sum correction whose title avoids the requested parents
disappears before combining the resulting graph with other terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Network Network.Flow Carrier
open Acceleration.Register (title)
open Acceleration.Support (Space)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} {n : ℕ} {P : Fin n → Finset Site}

def fill (P : Fin n → Finset Site) (a : Site → A)
    (x : ∀ i, ↥(P i) → A) (z : Site) :=
  if h : ∃ i, z ∈ P i then x h.choose ⟨z,h.choose_spec⟩ else a z

theorem fill_on (hp : Pairwise (fun i j => Disjoint (P i) (P j)))
    (a : Site → A) (x : ∀ i, ↥(P i) → A) (i : Fin n) (z : ↥(P i)) :
    fill P a x z.val = x i z := by
  have h : ∃ j, z.val ∈ P j := ⟨i,z.property⟩
  have he : h.choose = i := Classical.byContradiction fun hn =>
    Finset.disjoint_left.mp (hp hn) h.choose_spec z.property
  rw [fill,dite_eq_left h]
  have h₀ (j) (hj : z.val ∈ P j) (hji : j = i) : x j ⟨z.val,hj⟩ = x i z := by subst j; rfl
  exact h₀ _ _ he

theorem fill_off (a : Site → A) {x y : ∀ i, ↥(P i) → A} {i : Fin n}
    (he : ∀ j, j ≠ i → x j = y j) {z : Site} (hz : z ∉ P i) :
    fill P a x z = fill P a y z := by
  unfold fill
  split
  · rename_i h
    rw [he h.choose (fun hi => hz (hi ▸ h.choose_spec))]
  · rfl

variable [Fintype A] {κ : Type} {F : Frame κ} {u v r s H : ℝ} {m k : ℕ}
    {Y : Finset Site} {K : Site → Word A m → Law A}

theorem masked (L : Acceleration.Support.Layout F u v r s P Y) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (d : ∀ i, Activity A (Space F u r (P i)) (P i)) (a : Site → A)
    (i : Fin n) (h : Count.Connected H (P i)) (hH : 0 ≤ H)
    (hk : k ≤ m) (hl : 54*H ≤ k) (hc : Spin.Central m k K)
    (hy : Disjoint Y (title m (P i))) (hz : ∑ x, d i x = 0) :
    transmit L η hA hu d (fun x => kernels K Y (fill P a x)) = 0 := by
  refine transmit_unused L η hA hu d _ i (fun x y he => ?_) hz
  exact ignores h hH hk hl hc hy (fun _ h₀ => fill_off a he h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
