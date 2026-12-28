module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Cross
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! Uniform transit through the unpunctured belt on the actual
finite free graph. Only after this estimate is established will a
record of rectangles be removed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory StatisticalMechanics Filter
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos twoPoint_nonneg)
open NonGaussian.Bridge (freeGraph response_le_twoPoint)
open NonGaussian.Relative (clock)
open Ramp (Gap)
open Ramp.Budget.Geometry (belt core_cover)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L : ℕ} {K η γ : ℝ}

theorem of_protected (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hk : 0 < K) (p : Protected ν L K) (hη : 0 < η) (hη' : η ≤ 1)
    (hγ : 100*γ ≤ η) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {R i : ℕ} {D Λ : Finset Site}
      (g : Gap c R D), (R:ℝ)/2^i = N → 1/g.width ≤ N^γ →
      move c (box (2*R)) ⊆ Λ → Mesh.Transit ν g Λ N η k := by
  have hη₀ : 0 < η/16 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)/(η/16))
  have hn' : (k:ℝ) ≤ η/16 * n := (div_le_iff₀' hη₀).mp hn.le
  let m := 2*(n+26)
  have hm : Odd (m+1) := ⟨n+26,rfl⟩
  have hm' : n+1+25 ≤ m := by unfold m; omega
  obtain ⟨A,B,hA,hB,h⟩ := recurrence hν ht
    (show L+1 ≤ 2^L from Nat.lt_two_pow_self) hk p hm (by omega)
  have hP := tendsto_rpow_atTop hη₀
  filter_upwards [eventually_ge_atTop (1:ℝ),hP.eventually_ge_atTop 32,
    hP.eventually_ge_atTop (16*2^L),hP.eventually_ge_atTop (32*A*2^(n+1)),
    hP.eventually_ge_atTop (64*B),
    hP.eventually_ge_atTop (3 * Real.exp 1 * (((n+1:ℕ):ℝ)+1))]
    with N hN hp hd ha hb hx
  intro c R i D Λ g hr hw hΛ a b h₁ h₂ h₃
  let P := N^(η/16)
  obtain ⟨j,hj,hu,hj',hl,hl'⟩ := spacing g hη hη' hγ hN hr hw (rfl : N^(η/16) = P) hp hd
  have hP₁ : 1 ≤ P := le_trans (by norm_num : (1:ℝ) ≤ 32) hp
  have hR : 2^j ≤ R := by
    exact_mod_cast (one_le_div (by positivity : 0 < (2:ℝ)^j)).mp
      ((one_le_pow₀ hP₁).trans hj)
  let f := fun z => if hz : z ∈ Λ then (⟨z,hz⟩ : ↥Λ) else a
  have hf : ∀ z ∈ belt g, (f z).val = z := by
    intro z hz
    have he : z ∈ Λ := hΛ (core_cover g ∅ 0 (by rwa [Mesh.core_empty]))
    simp only [f,dite_eq_left he]
  refine ⟨f,hf,?_⟩
  let μ := NonGaussian.Bridge.Occupation.law (freeGraph betaChi_pos.le Λ) a b
  let Γ := Mesh.unit ν (2^j)
  let G := twoPoint ν (b.val-a.val)
  let F := scaled μ (clock f) (belt g) Γ
  have hΓ : 0 < Γ := Mesh.unit_pos hν (one_le_pow₀ one_le_two)
  have hg : 0 ≤ G := twoPoint_nonneg hν _
  have hf' : ∀ τ, 0 < τ → 0 ≤ F τ := fun _ _ => laplace_nonneg ..
  have hf'' : ∀ τ, 0 < τ → F τ ≤ G := by
    intro τ hτ
    refine (laplace_le μ (clock f) (belt g) (div_pos hτ hΓ).le).trans ?_
    unfold μ
    rw [NonGaussian.Bridge.Occupation.total_real]
    exact response_le_twoPoint hν le_rfl a b
  have hi := iteration (n := n+1) hP₁ hg F hf''
    (fun j' hj'' => halve hP₁ hl hl' hg hA.le ha (by positivity) hu hB.le hb hm'
      F hf' (h g a b f hf hj' h₁ h₂ h₃) hj'')
  have hc := cutoff hν hN (rfl : N^(η/16) = P) hp hR hu
  refine (lower_tail μ (clock f) (belt g) (by positivity) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans
    (power_tail hg hN rfl hn' hx)

theorem of_projection (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hL : 10 ≤ L) (p : Projection L) (hη : 0 < η) (hη' : η ≤ 1)
    (hγ : 100*γ ≤ η) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {R i : ℕ} {D Λ : Finset Site}
      (g : Gap c R D), (R:ℝ)/2^i = N → 1/g.width ≤ N^γ →
      move c (box (2*R)) ⊆ Λ → Mesh.Transit ν g Λ N η k := by
  obtain ⟨K,hK,h⟩ := protected_of_projection hν ht hL p
  exact of_protected hν ht hK h hη hη' hγ k

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hp : ∃ L, 10 ≤ L ∧ Projection L) (hη : 0 < η) (hη' : η ≤ 1)
    (hγ : 100*γ ≤ η) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {R i : ℕ} {D Λ : Finset Site}
      (g : Gap c R D), (R:ℝ)/2^i = N → 1/g.width ≤ N^γ →
      move c (box (4*R)) ⊆ Λ → Mesh.Transit ν g Λ N η k := by
  obtain ⟨L,hL,p⟩ := hp
  filter_upwards [of_projection hν ht hL p hη hη' hγ k] with N h
  intro c R i D Λ g hr hw hv
  refine h g hr hw (fun x hx => hv ?_)
  exact in_cube.mpr ((in_cube.mp hx).trans (Nat.cast_le.mpr (by omega : 2*R ≤ 4*R)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
