module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Record

/-! Restrict the alarm to tasks that were actually eligible for inspection. In particular it cannot read into the hole reserved for smaller concentric bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March

open Finset Function MeasureTheory
open Shield.Tree (Balls Through Grid Density roots)
open Sweep (State Runs Covered Live start)
open Ledger (Stamp Register)
open Frontier (Batch Layout)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {Z : Zone B} {L : Layout T}
    {θ R r l M D : ℝ} {h m n : ℕ}

def Visit (Z : Zone B) (l : ℝ) (i : T) :=
  Z.use i ∧ l < dist Z.z (B.center i) ∧ dist Z.z (B.center i) ≤ Z.outer + B.radius i/30

def Crossing (Z : Zone B) (l : ℝ) (L : Layout T) (I : Finset T) :=
  Batch L 0 I ∧ ∀ i ∈ I, Visit Z l i

variable [Fintype T] {Ω A U : Type} [MeasurableSpace Ω] [DecidableEq U]
    {μ ν : Measure Ω} {J : T → Ω → ℝ} {a : Ω → A} {H : ℕ → Stamp E U}

theorem History.crossing (X : History Z L R l J a θ μ ν)
    (hf : Band Z L m n h R r l) (hg : Register H B L m D) (hd : Density B m M D)
    (hx : (H 0).horizon ≤ (H 0).ratio * (((h+1:ℕ):ℝ)*r)) (G : Grid E) :
    Runs (Covered (roots G B m (n+1) Z.z R r h) (2^m) (Crossing Z l L)) J a θ μ ν := by
  let run : Live T Ω := fun s u v => X.live s u v ∧ Legal Z R s ∧ Separate L s ∧
    ∀ i, s i ≠ .fresh → Visit Z l i
  refine ⟨run,⟨X.initial,Legal.start _ _,Separate.start _,fun _ h => (h rfl).elim⟩,?_⟩
  intro s u v hu hv hs
  obtain ⟨hw,ho,he,hl⟩ := hs
  by_cases ht : Through B s m Z.z R r h
  · refine .stopped ?_ (X.seen hw)
    obtain ⟨w,h₁,h₂,h₃⟩ := hg.outer hd hf.radius hf.depth hf.bottom ht he.scattered
      (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hx G
    refine ⟨w,h₁,h₂,fun S hS hcard hj => ⟨h₃ S hS hcard hj,fun i hi => hl i ?_⟩⟩
    simp [hj i hi]
  rcases next_or_closed Z s with ⟨i,hi⟩|hc
  · have ht' := lt_of_not_ge fun hx => ht (ho.through hf.corridor hi.toActive hx)
    refine (X.more hu hv hw ho he i hi ht').move hi.fresh ?_
    intro m' hm _ _ h'
    refine ⟨h',ho.step hf.corridor hi hm,he.step hi ho.toOrdered hf.spacing _,?_⟩
    intro j hj
    by_cases hij : j = i
    · subst j
      exact ⟨hi.use,ht',hi.rim⟩
    rw [update_of_ne hij] at hj
    exact hl j hj
  exact .ended (X.done hu hv hw ho he hc fun _ hx => ho.inside hf.corridor hf.radius ht hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March
end
