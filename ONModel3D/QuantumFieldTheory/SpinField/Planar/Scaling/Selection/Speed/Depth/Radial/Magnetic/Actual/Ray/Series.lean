module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Realize

/-! One finite prediction panel determines all orders at a base
time. We use a common family of interpolation points across panels.
Early invalid degrees are set to zero separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray

open Filter Finset Reference Meet Meet.Reading Meet.Weight
open Word.Arm (Sampling)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s N : ℕ}
    (u : ∀ k, Sampling X (k+1)) (F : ℕ → X → Reverse.Row A s)

def unit (F : X → Reverse.Row A s) : Prop := ∀ x, ‖x‖ ≤ 1 → F x 1 = 0

def graded (k : ℕ) (F : X → Reverse.Row A s) : Prop :=
  ∀ f, ∃ p : Coeff X ℝ k, ∀ x, p (fun _ => x) = F x f

def row : Row (Test.tests A) X where
  terms n := Nat.casesOn (motive := fun m => Coeff X (Test.Dual A) m) n 0
    (fun k => if unit (F k) then restore (u k) (F k) else 0)
  zero := rfl
  unit k v := by
    change (if unit (F k) then restore (u k) (F k) else 0) v _ = 0
    split
    · exact restore_unit _ _ (by assumption) _
    rfl

theorem terms {k : ℕ} (h : unit (F k)) :
    (row u F).terms (k+1) = restore (u k) (F k) := ite_eq_left h

theorem diagonal {k : ℕ} (h : unit (F k)) (hg : graded (k+1) (F k)) (x : X) :
    (row u F).terms (k+1) (fun _ => x) = Reverse.extend (F k x) := by
  rw [terms u F h,restore_diagonal _ _ hg]

theorem polynomial (n : ℕ) (h : ∀ k < n, unit (F k) ∧ graded (k+1) (F k)) (x : X) :
    (row u F).terms.partialSum (n+1) x = Reverse.extend (∑ k ∈ range n, F k x) := by
  rw [FormalMultilinearSeries.partialSum,sum_range_succ',Row.zero,_root_.zero_apply,add_zero,
    map_sum]
  exact sum_congr rfl fun k hk => diagonal u F (h k (mem_range.mp hk)).1 (h k (mem_range.mp hk)).2 x

variable [MeasurableSpace A] [BorelSpace A]
    {S : ℕ → ℕ} {G : ∀ j, ℕ → X → Reverse.Row A (S j)}
    {q : ℕ → Letters A} {l : Filter ℕ} [l.NeBot]

def priced (l : Filter ℕ) (q : ℕ → Letters A) (G : ∀ j, ℕ → X → Reverse.Row A (S j)) : Prop :=
  ∀ k, ∃ m a : ℕ, ∃ B ≥ (0:ℝ), ∀ᶠ j in l, ∀ x, ‖x‖ ≤ 1 →
    Reverse.Cost (q j) m a B (G j k x)

omit [Nonempty A] [NormedSpace ℝ X] [l.NeBot] in
theorem priced.unit (h : priced l q G) (k : ℕ) : ∀ᶠ j in l, Ray.unit (G j k) := by
  obtain ⟨m,a,B,_,hc⟩ := h k
  exact hc.mono fun j hj x hx => (hj x hx).zero

theorem returning (h : priced l q G)
    (he : ∀ k x, ‖x‖ ≤ 1 → ∀ T y, ∃ c : ℝ, Tendsto
      (fun j => Reverse.extend (G j k x) ((Test.tests A).word T y)) l (𝓝 c)) :
    ∃ r, Row.Returns l (fun j => row u (G j)) r := by
  refine Row.realize ?_ ?_
  · intro k
    obtain ⟨m,a,B,hB,hc⟩ := h k
    refine ⟨a,‖(u k).restore‖*B,mul_nonneg (norm_nonneg (u k).restore) hB,?_⟩
    filter_upwards [hc,h.unit k] with j hj hu v
    rw [terms _ _ hu]
    exact restore_bound _ _ hB (fun x hx => (hj x hx).spatial hB) v
  intro k v T y
  obtain ⟨c,hc⟩ := restore_limit (u k) (G := fun j => G j k)
    (fun x hx => Test.pointwise (he k x hx)) v ((Test.tests A).word T y)
  exact ⟨c,hc.congr' ((h.unit k).mono fun j hj =>
    congrArg (fun M : Coeff X (Test.Dual A) (k+1) => M v ((Test.tests A).word T y))
      (terms u (G j) hj).symm)⟩

theorem calibrated_limit (h : priced l q G) {r : Row (Test.tests A) X}
    (hr : Row.Returns l (fun j => row u (G j)) r)
    {D : Detector A X} (hN : D.sites ⊆ box N) (hs : ∀ j, N ≤ S j)
    (hg : ∀ k, ∀ᶠ j in l, graded (k+1) (G j k))
    (hc : ∀ k, ∀ᶠ j in l, ∀ x, Reverse.center D hN (hs j) (G j k x) =
      if k+1 = 1 then x else 0) :
    r.forward D = FormalMultilinearSeries.id ℝ X 0 := by
  apply hr.calibrated
  intro k v
  filter_upwards [h.unit k,hg k,hc k] with j hu hg hc
  rw [Row.forward,ContinuousLinearMap.compFormalMultilinearSeries_apply',terms _ _ hu]
  exact calibrated _ _ _ _ _ hg hc (Nat.succ_pos _) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray
end
