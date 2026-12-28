module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Previous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Block

/-! Every record of a slow subinterval belongs to one common set of
prepared scales. Keeping a buffer on either side permits both backward
and forward tests of any fixed depth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter NonGaussian Budget Threshold StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X)
open Retain.Record (Prepared)

variable {α H : ℝ}
local notation "ν" => XY.freeState betaChi
local notation "χ" => dyadicLog (X betaChi)

theorem poor (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j)) (h : ¬ Quiet) :
    ∃ (P : ℕ → Prop) (i j : ℕ → ℕ), Prepared ν (α/2) P ∧
      (∀ n, n+1 ≤ i n) ∧ (∀ n, j n = i n + (n+1)) ∧
      (∀ n, χ (j n) - χ (i n) ≤ 15/8 * ((j n:ℝ) - i n)) ∧
      ∀ n v, i n ≤ v → v ≤ j n → IsRecord χ (1+α/2) v → P v := by
  obtain ⟨i,j,hi,hj,hpoor,hgap⟩ := buffered h
  let P := fun v => IsRecord χ (1+α/2) v ∧ ∃ n, i n ≤ v ∧ v ≤ j n
  refine ⟨P,i,j,prepare hα hα' hH hu (fun _ hv => hv.1) ?_,hi,hj,hpoor,?_⟩
  · intro a d ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hgap ε hε).and (eventually_ge_atTop (a+d)))
    filter_upwards [eventually_gt_atTop ((Finset.range N).sup j)] with v hv hv'
    obtain ⟨n,h₁,h₂⟩ := hv'.2
    have hn : N ≤ n := by
      by_contra! hn
      exact hv.not_ge (h₂.trans (Finset.le_sup (f := j) (Finset.mem_range.mpr hn)))
    obtain ⟨hg,had⟩ := hN n hn
    exact hg _ (by omega) (by omega)
  exact fun n _ h₁ h₂ hr => ⟨hr,n,h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
