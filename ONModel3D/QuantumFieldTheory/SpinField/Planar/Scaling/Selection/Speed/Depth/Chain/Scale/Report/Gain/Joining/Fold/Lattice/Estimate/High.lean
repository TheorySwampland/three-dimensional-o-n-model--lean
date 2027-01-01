module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Physical.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Physical.Available
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the order before choosing a visiting range and then make its discrete differences arbitrarily small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Filter Real Reference Meet
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open StatisticalMechanics (move)
open Word.Survey (Sheet innerSheet)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m n j N B C M K : ℕ} {e : Site} {x : X} {S : Finset Site}
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {D Z H δ : ℝ}

def High (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ)
    (U : ℤ → Reference.Expansion ℕ A X) (k m : ℕ) :=
  ∀ B M : ℕ, 1 ≤ B → ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ n : ℕ, (n:ℝ) ≤ exp (B*window a s) →
    ∀ f : (↥(box n) → A) → ℝ, (∀ y, |f y| ≤ 1) →
    ∀ e : Site, ‖e‖ ≤ 1 → ∀ j : ℕ, (j:ℝ) ≤ exp (B*window a s) →
      |(fwdDiff 1)^[m+1] (fun i' : ℕ => read (U i) s k x (i' • e) f) j| ≤ a s^M

set_option maxHeartbeats 1000000 in
theorem high (ha : PositiveScale l a) (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (hh : ∀ s i, Homogeneous (q s i)) (hc : ∀ i, Compatible (U i))
    (hd : RowCost l a T q U k C 2) (hp : Available l T q)
    (ho : Omitted l a T q U k) : High l a T U k (2*C+2) := by
  let m := 2*C+2
  obtain ⟨ν,hν,hp⟩ := hp
  obtain ⟨K,_,D,_,hD⟩ := Physical.result (A := A) hν m
  intro B M hB
  let W := B+M+C+4
  have h₀ : B+1 ≤ W := by unfold W; omega
  filter_upwards [hp,ha.pos,ha.large,ha.window_top.eventually_ge_atTop D,
    capacity ha B m K W h₀,hd.moved ha hq hh (2*W),ho (2*W) (M+1) (by omega),
    absorb ha ((2:ℝ)^m+2) M] with s hp hs hl hd' hcap hz hr hb i hi hj hk x hx n hn f hf e he j hj'
  have hi' : (i.natAbs:ℝ) ≤ ((2*W:ℕ):ℝ)*window a s := hi.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le_one.trans hl))
  let N := ⌈exp (((2*W:ℕ):ℝ)*window a s)⌉₊
  obtain ⟨L,P,κ,δ,hP⟩ := hp i hj
  obtain ⟨h₁,h₂,h₃⟩ := hcap n j hn hj'
  refine (difference_le (hq s i) (hh s i) he h₁ f hf (hc i) (hr i hi' hj hk x hx e he)
    (hz i hi' hj hk x hx) (pow_nonneg hs.le _) ?_).trans hb
  have h₄ : D ≤ exp (window a s) := hd'.trans (by linarith [add_one_le_exp (window a s)])
  have h₅ := damp (C := C) (W := W) (M := M+1) (m := m) hl rfl (by omega)
    h₄ (by positivity : 0 ≤ ((n+j+m+2:ℕ):ℝ)/((N/4:ℕ):ℝ)) h₃
  exact (mul_le_mul_of_nonneg_right (hD hP h₂ f hf e he) (exp_pos _).le).trans
    (h₅.trans (pow_le_pow_left₀ (exp_pos _).le (accuracy hs _) 2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
