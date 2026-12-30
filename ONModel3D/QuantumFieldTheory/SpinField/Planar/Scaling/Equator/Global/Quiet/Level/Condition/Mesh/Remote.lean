module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Surface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rapid classical decoupling on the plane given any earlier angle
record. Only the compact patch needs field bounds. The other
observation may extend to the whole distant lattice. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Critical.Interaction Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Plane (place)
open Equator.Prior (flat)
open Turn (ensemble tilted)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ τ κ α A : ℝ} {a : ℕ → Spacing}

theorem shrink (hτ : τ < 1) (hA : 1 ≤ A) (k : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b →
      0 < M ∧ 0 < b ∧ M^(-((1+τ)/2)) ≤ b/A ∧ A*(1/(M*(b/A))^(k+1)) ≤ 1/(M*b)^k := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (show 0 < (1-τ)/2 by linarith)).eventually_ge_atTop A,
    (tendsto_rpow_atTop (sub_pos.mpr hτ)).eventually_ge_atTop (A^(k+2))] with M hm hg hh b hb
  have hb' : 0 < b := (Real.rpow_pos_of_pos hm _).trans_le hb
  refine ⟨hm,hb',?_,?_⟩
  · rw [le_div_iff₀ ha]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
    rw [← Real.rpow_add hm,show -((1+τ)/2)+(1-τ)/2 = -τ by ring]
    exact hb
  let L := M*(b/A)
  have he : M*b = A*L := by unfold L; field_simp
  have hl : A^(k+1) ≤ L := by
    apply le_of_mul_le_mul_left _ ha
    rw [← pow_succ',← he]
    refine hh.trans ?_
    rw [show 1-τ = 1+ -τ by ring,Real.rpow_add hm,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hb hm.le
  change A*(1/L^(k+1)) ≤ _
  have hL : 0 < L := by unfold L; positivity
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,he,
    mul_pow,← mul_assoc,← pow_succ',pow_succ' L k]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem remote (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ) (c : Spacing)
    (hτ : τ < 1) (hκ : 0 < κ) (hα : 0 < α) (hA : 0 ≤ A) (k : ℕ) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b → b ≤ 1 →
      ∀ᶠ j in atTop, ∀ᶠ Λ : Finset Site in atTop,
      ∀ {f : ↥Λ → ℝ} {X : Finset UniqueCFT.Entropy.Sweep.Site} {J Y : Finset Site},
      0 ≤ f → J ⊆ Λ → (∀ x ∈ J, x 0 = 0) → flat X ⊆ Λ →
      (∀ i ∈ X, (a j).val * ‖place i‖ ≤ κ) →
      (∀ i ∈ X, ∀ u : ↥Λ, (a j).val * dist u.val (place i) ≤ 2*b →
        f u ≤ A*M^(3-Δ)*dose z (a j)) →
      (∀ i ∈ X, ∀ u : ↥Λ, (a j).val * dist u.val (place i) ≤ b →
        α*M^(3-Δ)*dose z (a j) ≤ f u) →
      (∀ i ∈ X, ∀ y ∈ Y, b ≤ (a j).val * dist (place i) y) →
      Equator.Prior.cmi (ensemble (tilted f)) J (flat X) Y ≤ 1/(M*b)^k := by
  intro z
  filter_upwards [shrink hτ (show (1:ℝ) ≤ 8 by norm_num) k,
    bounded hν hS hp ha hl hs hc c (show (1+τ)/2 < 1 by linarith)
      (show 0 < κ+1 by positivity) hα hA (show 0 ≤ 40000*(|(1:ℝ)|+1)*(3:ℕ) by positivity)
      (k+1)] with M hm hv b hb hb'
  obtain ⟨hM,hb₀,hg,hp'⟩ := hm b hb
  filter_upwards [hv _ hg,ha.eventually_lt_const (show 0 < b/8 by positivity)] with j hj hu
  have ha' : 0 < (a j).val := (a j).property
  let d := b / (a j).val
  have hd : 8 ≤ d := (le_div_iff₀ ha').mpr (by linarith only [hu])
  have hd' : (a j).val*d = b := mul_div_cancel₀ _ ha'.ne'
  filter_upwards [hj] with Λ hΛ
  intro f X J Y hf hJ hJ₀ hX hn hi hlo hsep
  rcases X.eq_empty_or_nonempty with rfl | hx
  · simp only [Equator.Prior.cmi,flat,image_empty,union_empty,add_sub_cancel_right,sub_self]
    positivity
  have hnear : ∀ x ∈ flat X ∪ Cut.surface hx Λ d, ∃ i ∈ X,
      (a j).val * dist x (place i) ≤ b := by
    intro x h
    rcases mem_union.mp h with h | h
    · obtain ⟨i,hix,rfl⟩ := mem_image.mp h
      exact ⟨i,hix,by simp [hb₀.le]⟩
    obtain ⟨i,hix,he⟩ := Cut.beside hx hd h
    exact ⟨i,hix,(mul_le_mul_of_nonneg_left he ha'.le).trans_eq hd'⟩
  refine (Cut.screen hx f hd hX (fun i hi y hy =>
    (div_le_iff₀' ha').mpr (hsep i hi y hy)) J).trans ?_
  refine le_trans ?_ ((show 1/(M*(b/8))^(k+1) ≤ 8*(1/(M*(b/8))^(k+1)) by
    linarith only [show 0 < 1/(M*(b/8))^(k+1) by positivity]).trans hp')
  refine hΛ hf (union_subset (union_subset hJ hX) (filter_subset _ _))
    (fun _ h => ((Cut.covered hx hJ₀).mono h).thin) ?_ ?_ ?_ ?_
  · intro x h
    obtain ⟨i,hix,he⟩ := hnear x h
    have ht := norm_sub_norm_le x (place i)
    rw [← dist_eq_norm] at ht
    linarith only [mul_le_mul_of_nonneg_left ht ha'.le,he,hn i hix,hb']
  · intro x h u hux
    obtain ⟨i,hix,he⟩ := hnear x h
    apply hi i hix u
    linarith only [hux,he,hb₀,mul_le_mul_of_nonneg_left (dist_triangle u.val x (place i)) ha'.le]
  · intro x h u hux
    obtain ⟨i,hix,rfl⟩ := mem_image.mp h
    exact hlo i hix u (by linarith only [hux,hb₀])
  intro x h y hy
  obtain ⟨i,hix,rfl⟩ := mem_image.mp h
  linarith only [hd',mul_le_mul_of_nonneg_left (Cut.away hx hd hy hix) ha'.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
