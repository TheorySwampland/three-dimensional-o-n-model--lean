module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! Uniform lower-tail bound for the time spent in an unpunctured
separator. The ratio of scales, the belt width and the requested
power are chosen before the finite volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (twoPoint)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Relative (clock)
open Equator.Window.Ramp (Gap)
open Equator.Window.Ramp.Budget.Geometry (belt core_cover)
open Equator.Window.Bridge.Mesh (unit core_empty)
open Equator.Window.Bridge.Transit (spacing scaled laplace_nonneg laplace_le iteration
  halve lower_tail power_tail)

variable {η γ : ℝ}

theorem uniform (ht : Current.BoundedTwist)
    (hη : 0 < η) (hη' : η ≤ 1)
    (hγ : 100*γ ≤ η) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : Length.Band) {c : Site} {R i : ℕ} {D Λ : Finset Site}
      (g : Gap c R D), (R:ℝ) * Thermal.m β ≤ 1 → (R:ℝ)/2^i = N → 1/g.width ≤ N^γ →
      move c (box (2*R)) ⊆ Λ → Transit β g Λ N η k := by
  obtain ⟨L,_,K,hk,p⟩ := Projection.protected_of_twist ht
  have hη₀ : 0 < η/16 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)/(η/16))
  have hn' : (k:ℝ) ≤ η/16 * n := (div_le_iff₀' hη₀).mp hn.le
  let m := 2*(n+26)
  have hm : Odd (m+1) := ⟨n+26,rfl⟩
  have hm' : n+1+25 ≤ m := by unfold m; omega
  obtain ⟨A,B,hA,hB,h⟩ := recurrence ht
    (show L+1 ≤ 2^L from Nat.lt_two_pow_self) hk p hm (by omega)
  have hP := tendsto_rpow_atTop hη₀
  filter_upwards [eventually_ge_atTop (1:ℝ),hP.eventually_ge_atTop 32,
    hP.eventually_ge_atTop (16*2^L),hP.eventually_ge_atTop (32*A*2^(n+1)),
    hP.eventually_ge_atTop (64*B),
    hP.eventually_ge_atTop (3 * Real.exp 1 * (((n+1:ℕ):ℝ)+1))]
    with N hN hp hd ha hb hx
  intro β c R i D Λ g hmβ hr hw hΛ a b h₁ h₂ h₃
  let P := N^(η/16)
  obtain ⟨j,hj,hu,hj',hl,hl'⟩ := spacing g hη hη' hγ hN hr hw (rfl : N^(η/16) = P) hp hd
  have hP₁ : 1 ≤ P := le_trans (by norm_num : (1:ℝ) ≤ 32) hp
  have hR : 2^j ≤ R := by
    exact_mod_cast (one_le_div (by positivity : 0 < (2:ℝ)^j)).mp
      ((one_le_pow₀ hP₁).trans hj)
  let f := fun z => if hz : z ∈ Λ then (⟨z,hz⟩ : ↥Λ) else a
  have hf : ∀ z ∈ belt g, (f z).val = z := by
    intro z hz
    have he : z ∈ Λ := hΛ (core_cover g ∅ 0 (by rwa [core_empty]))
    simp only [f,dite_eq_left he]
  refine ⟨f,hf,?_⟩
  let μ := NonGaussian.Bridge.Occupation.law (freeGraph (Length.in_band β.property).1.le Λ) a b
  let Γ := unit (XY.freeState β) (2^j)
  let G := twoPoint (XY.freeState β) (b.val-a.val)
  let F := scaled μ (clock f) (belt g) Γ
  have hΓ : 0 < Γ := unit_pos β (one_le_pow₀ one_le_two)
  have hg : 0 ≤ G := (Length.Return.Active.band β).twoPoint_nonneg _
  have hf' : ∀ τ, 0 < τ → 0 ≤ F τ := fun _ _ => laplace_nonneg ..
  have hf'' : ∀ τ, 0 < τ → F τ ≤ G := by
    intro τ hτ
    refine (laplace_le μ (clock f) (belt g) (div_pos hτ hΓ).le).trans ?_
    unfold μ
    rw [NonGaussian.Bridge.Occupation.total_real]
    exact Length.Arrival.response_le (Length.in_band β.property).1.le le_rfl a b
  have hi := iteration (n := n+1) hP₁ hg F hf''
    (fun j' hj'' => halve hP₁ hl hl' hg hA.le ha (by positivity) hu hB.le hb hm'
      F hf' (h β g a b f hmβ hf hj' h₁ h₂ h₃) hj'')
  have hc := cutoff β hN (rfl : N^(η/16) = P) hp hR hu
  refine (lower_tail μ (clock f) (belt g) (by positivity) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans
    (power_tail hg hN rfl hn' hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Transit
