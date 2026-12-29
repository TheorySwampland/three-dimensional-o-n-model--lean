module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Room
import Mathlib.Tactic.Linarith

/-! A finite hierarchy of tests for the same mixed tensor readings.
At each accuracy only finitely many word lengths are used. The
exterior positions range over compact separated configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open scoped Topology

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {F : Entries} {m : ℕ}

def tolerance (m : ℕ) := 1 / (m + 1 : ℝ)

def Fits (b : ℕ → Length.Band) (a z : ℕ → Spacing) (X : ℕ → Table)
    (F : Entries) (m : ℕ) : Prop :=
  ∀ n ≤ m, ∀ (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → relative y x ∈ room m n → ∀ i j,
      ∃ δ > (0:ℝ), ∀ᶠ k in atTop, ∀ w : Fin n → Site,
        dist (position (a k) ∘ w) (relative y x) < δ →
          dist (entry (b k) (z k) (X k i j) l w) (F n l y i j x) ≤ tolerance m

def Close (b : Length.Band) (a z : Spacing) (X Y : Table) (m : ℕ) : Prop :=
  ∀ n ≤ m, ∀ (l : Fin n → Fin 2) (i j : Fin 3) (w : Fin n → Site),
    position a ∘ w ∈ room m n →
      dist (entry b z (X i j) l w) (entry b z (Y i j) l w) ≤ 2 * tolerance m

variable {X Y : ℕ → Table}

theorem Fits.close (hx : Fits b a z X F m) (hy : Fits b a z Y F m) :
    ∀ᶠ k in atTop, Close (b k) (a k) (z k) (X k) (Y k) m := by
  refine (eventually_all_finite (Set.finite_Iic m)).mpr fun n hn =>
    eventually_all.mpr fun l => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let P (A : Set (Config 2 n)) := ∀ᶠ k in atTop, ∀ w : Fin n → Site,
    position (a k) ∘ w ∈ A → dist (entry (b k) (z k) (X k i j) l w)
      (entry (b k) (z k) (Y k i j) l w) ≤ 2 * tolerance m
  refine (room_compact m n).induction_on (p := P) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ h => h.elim
  · exact fun _ _ h u => u.mono fun _ hk w hw => hk w (h hw)
  · intro A B ha hb
    exact (ha.and hb).mono fun _ hk w hw => hw.elim (hk.1 w) (hk.2 w)
  intro y hy'
  have he : relative y 0 = y := funext fun _ => sub_zero _
  have hi := room_distinct hy'
  have hrel : relative y 0 ∈ room m n := by rwa [he]
  obtain ⟨δ,hδ,h₁⟩ := hx n hn l y 0 hi hrel i j
  obtain ⟨γ,hγ,h₂⟩ := hy n hn l y 0 hi hrel i j
  rw [he] at h₁ h₂
  refine ⟨Metric.ball y (min δ γ),mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds y (lt_min hδ hγ)),?_⟩
  filter_upwards [h₁,h₂] with k hk ht w hw
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp (Metric.mem_ball.mp hw)
  rw [two_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add (hk w h₃) (ht w h₄))

theorem reads_of_close (h : ∀ m : ℕ, ∃ Y : ℕ → Table, Fits b a z Y F m ∧
    ∀ᶠ k in atTop, Close (b k) (a k) (z k) (X k) (Y k) m) : Reads b a z X F := by
  intro n l y x hi i j ε hε
  have ht : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,⟨hn,hr⟩,he⟩ := ((room_covers hi).and
    (ht.eventually_le_const (by positivity : 0 < ε/3))).exists
  obtain ⟨Y,hY,hc⟩ := h m
  obtain ⟨δ,hδ,hd⟩ := hY n hn l y x hi (mem_of_mem_nhds hr) i j
  obtain ⟨γ,hγ,hg⟩ := Metric.mem_nhds_iff.mp hr
  refine ⟨min γ δ,lt_min hγ hδ,?_⟩
  filter_upwards [hc,hd] with k hk ht w hw
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hw
  have hv := hk n hn l i j w (hg (Metric.mem_ball.mpr h₁))
  exact (dist_triangle _ _ _).trans ((add_le_add hv (ht w h₂)).trans (by linarith only [he]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
end
