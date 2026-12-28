module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Progress
import Mathlib.Order.Filter.Finite

/-! Choose the isolation margin for the entire local class, before
choosing the elimination order. This leaves the analytic estimate
free to choose its order as a function of the smallest gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Set Filter
open QFTInfra.Foundation (Config Point)

def Isolates (N : ℕ) (s α a : ℝ) : Prop :=
  ∀ x : Table N s, ¬ Apart x.x s a →
    ∃ b ∈ Icc α a, ∃ A, Isolated x.x A s b

theorem isolation (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ α > (0:ℝ), ∀ᶠ s : ℝ in atTop, Isolates N s α a := by
  choose c hc hg using fun n : ℕ => isolate (X := Point 2) (Fin (2*n)) ha
  have hn : (Finset.range (N+1)).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨m,_,hm⟩ := (Finset.range (N+1)).exists_min_image c hn
  have ht : ∀ᶠ s : ℝ in atTop, ∀ n ≤ N, ∀ x : Config 2 (2*n),
      (∃ i j, i ≠ j ∧ dist (x i) (x j) < s ^ (-a)) →
      ∃ b ∈ Icc (c n) a, ∃ A, Isolated x A s b :=
    (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ => hg n
  refine ⟨c m,hc m,?_⟩
  filter_upwards [ht] with s hs x hx
  unfold Apart at hx
  push Not at hx
  obtain ⟨b,hb,h⟩ := hs x.n x.size x.x hx
  exact ⟨b,⟨(hm x.n (Finset.mem_range.mpr (Nat.lt_succ_of_le x.size))).trans hb.1,hb.2⟩,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
