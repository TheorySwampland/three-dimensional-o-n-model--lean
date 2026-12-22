module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Drop

/-! For a fixed near price the paired drop is bounded everywhere. At nonzero offsets eight base lengths apart it is bounded by the reciprocal cube times the current decay constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open Normal (axis diag)
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

def Rate (μ : Measure (Configuration S)) (X : Site → (Configuration S → ℝ) → Prop)
    (l : ℕ) (M : ℝ) :=
  ∀ D : ℕ, l ≤ D → Cap μ X D (M*l/D)

theorem Cap.read_le (hc : Cap μ X l C) (h : Family μ r X) (hr : 2*r ≤ l) (hn : 0 ≤ C)
    (hF : X 0 F) (hz : (axis i).ht z = 0) {u : ℤ} (hu : (l:ℤ) ≤ u) :
    |read μ (axis i) F u z| ≤ C := by
  refine hc.distance h hr hn hF (h.move (h.mirror hF (.coordinate i) u) z) ?_
  have h₁ := (axis i).ht_bound (z + (axis i).mirror u 0) 0
  rw [map_add,hz,zero_add,Normal.ht_mirror,map_zero,sub_zero,Int.cast_zero,sub_zero,
    Int.cast_mul,Int.cast_ofNat] at h₁
  rw [dist_comm]
  have hl : (l:ℝ) ≤ u := by exact_mod_cast hu
  linarith only [hl,h₁,le_abs_self (2*(u:ℝ))]

theorem Cap.gamma_le (hc : Cap μ X l C) (h : Family μ r X)
    (hr : 2*r ≤ l) (hn : 0 ≤ C) (hF : X 0 F) (hz : (axis i).ht z = 0) :
    gamma μ F i l z ≤ 4*C := by
  have he : (l:ℤ) ≤ 2*l := by omega
  rw [gamma]
  linarith only [(abs_le.mp (hc.read_le h hr hn hF hz le_rfl)).2,
    (abs_le.mp (hc.read_le h hr hn hF hz he)).1,
    (abs_le.mp (hc.read_le h hr hn (h.reverse hF i) hz le_rfl)).2,
    (abs_le.mp (hc.read_le h hr hn (h.reverse hF i) hz he)).1]

theorem Rate.far (hc : Rate μ X l M) (h : Family μ r X) (hr : 2*r ≤ l)
    (hl : 0 < l) (hn : 0 ≤ M) (hF : X 0 F) (hz : (axis i).ht z = 0)
    (hij : j ≠ i) {m : ℕ} (hm : 0 < m)
    (hj : |z j| = (↑(8*l*m:ℕ):ℤ)) :
    gamma μ F i l z ≤ 2*M / (m:ℝ)^3 := by
  let d := 2*l*m
  have hd : 2*l ≤ d := Nat.le_mul_of_pos_right _ hm
  have hld : l ≤ d := by omega
  have hD : 4*d ≤ 8*l*m := by unfold d; rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have hc' := hc d hld
  have ht (t : ℕ) (ht : t ≤ d) := hc'.slide h (hr.trans hld) (by positivity) hF
    (h.reverse hF i) hij ht hD hj
  rw [gamma_eq h.reflection (h.localize hF).memLp hz]
  refine (sub_le_sub (abs_le.mp (ht _ hd)).2 (abs_le.mp (ht _ hld)).1).trans ?_
  unfold d
  push_cast
  field_simp
  linarith only [hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
