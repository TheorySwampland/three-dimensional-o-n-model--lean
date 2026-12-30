module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Channel

/-! Build the finite trail backwards from the main letter.
Every transition is fixed before selecting the lattice width or
any admissible sensor on that lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory
open Recovery.Letter (Sensor)
open UniqueCFT.Report (Law)
open Carrier.Tier (Trail Masks coarse)
open scoped Classical

variable {W B X Y : Type} [Fintype W] [Fintype B]
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {C : ∀ l, Sensor W 0 l → Prop} {K : W → Law B} {δ : ℝ}
    {H : W → Law X} {G : W → Law Y}

def Finish (C : ∀ l, Sensor W 0 l → Prop) (K : W → Law B) (δ : ℝ) (H : W → Law X) : Prop :=
  ∃ t : Trail X, ∀ l (P : Sensor W 0 l), C l P → t.Ready P K H δ

def Pass (C : ∀ l, Sensor W 0 l → Prop) (K : W → Law B) (δ : ℝ)
    (H : W → Law X) (G : W → Law Y) : Prop :=
  ∀ l (P : Sensor W 0 l), C l P → Masks (Carrier.Tier.pair P K H) (Carrier.Tier.pair P K G) δ

theorem last (h : ∀ l (P : Sensor W 0 l), C l P →
    Masks (Carrier.Tier.pair P K H) (coarse P K) δ) : Finish C K δ H := ⟨.last,h⟩

theorem Next.finish (h : Next H G) (hp : Pass C K δ H G) (hg : Finish C K δ G) :
    Finish C K δ H := by
  obtain ⟨J,rfl⟩ := h
  obtain ⟨t,ht⟩ := hg
  exact ⟨.next J t,fun l P hP => ⟨hp l P hP,ht l P hP⟩⟩

theorem walk {N : ℕ} {Z : ℕ → Type} [∀ k, Fintype (Z k)] [∀ k, Nonempty (Z k)]
    [∀ k, MeasurableSpace (Z k)] [∀ k, MeasurableSingletonClass (Z k)]
    (U : ∀ i, i ≤ N → W → Law (Z i))
    (hn : ∀ i (h : i < N), Next (U i h.le) (U (i+1) h))
    (hp : ∀ i (h : i < N), Pass C K δ (U i h.le) (U (i+1) h))
    (hf : Finish C K δ (U N le_rfl)) : Finish C K δ (U 0 (Nat.zero_le _)) := by
  have hh (i : ℕ) (hi : i ≤ N) : Finish C K δ (U i hi) := by
    induction hi using Nat.decreasingInduction with
    | self => exact hf
    | of_succ i hi ih => exact (hn i hi).finish (hp i hi) ih
  exact hh _ _

variable [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W]

theorem Finish.start (h : Finish C K δ H) (hp : ∀ l (P : Sensor W 0 l), C l P →
    Masks P (Carrier.Tier.pair P K H) δ) :
    ∃ t : Trail X, ∀ l (P : Sensor W 0 l), C l P → t.Start P K H δ := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun l P hP => ⟨hp l P hP,ht l P hP⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
