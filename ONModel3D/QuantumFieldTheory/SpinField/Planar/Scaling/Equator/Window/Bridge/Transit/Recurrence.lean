module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single estimate on one finite volume gives the entire
halving recurrence. The constants are independent of the width,
the radius and the starting and ending sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos twoPoint_nonneg)
open NonGaussian.Bridge (History freeGraph)
open NonGaussian.Relative (clock Clock)
open Ramp (Gap ball)
open Ramp.Budget.Geometry (belt core corner)
open Record.Contact (around)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L d i R m : ℕ}
    {c z : Site} {D Λ : Finset Site} {K : ℝ}

theorem outside (g : Gap c R D) {a b : Site}
    (hr : 16 * (2:ℝ)^i ≤ g.width*R)
    (ha : a ∈ ball c R g.low) (hb : b ∉ ball c R g.high) :
    a ∉ belt g ∧ b ∉ belt g := by
  have h (x) (hx : x ∈ belt g) := Mesh.near_end g ha hb (J := ∅) (w := 0) (z := x)
    (mem_filter.mpr ⟨hx,by simp⟩)
  have hp : 0 < (2:ℝ)^i := by positivity
  constructor
  · intro hx
    have hd := (h a hx).1
    rw [dist_self] at hd
    linarith only [hp,hr,hd]
  intro hx
  have hd := (h b hx).2
  rw [dist_self] at hd
  linarith only [hp,hr,hd]

def scaled {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (F : Clock Ω)
    (U : Finset Site) (Γ τ : ℝ) : ℝ :=
  laplace μ F U (τ/Γ)

theorem recurrence (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : L+1 ≤ 2^d) (hk : 0 < K) (p : Protected ν L K)
    (hm : Odd (m+1)) (hm' : 24 < m+1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {i R : ℕ} {Λ D : Finset Site} {c : Site}
      (g : Gap c R D) (a b : ↥Λ) (f : Site → ↥Λ), (∀ x ∈ belt g, (f x).val = x) →
      16 * (2:ℝ)^(i+d) ≤ g.width * R →
      a.val ∈ ball c R g.low → b.val ∉ ball c R g.high → b.val ∈ move c (box (2*R)) →
      let μ := NonGaussian.Bridge.Occupation.law (freeGraph betaChi_pos.le Λ) a b
      let F := scaled μ (clock f) (belt g) (Mesh.unit ν (2^i))
      ∀ τ : ℝ, 0 < τ →
      (levels g (2^i):ℝ) * F τ ≤ A * (1/τ) * F (τ/2) +
        B * ((R:ℝ)/2^i)^6 * τ^m * twoPoint ν (b.val-a.val) := by
  obtain ⟨C,hC,h⟩ := local_moment hν ht hd hm hm'
  have hL := multiplicity_pos L
  refine ⟨K * Real.exp 1 * (2*multiplicity L), K * 343 * C, by positivity, by positivity, ?_⟩
  intro i R Λ D c g a b f hf hr ha hb hy μ F τ hτ
  let Γ := Mesh.unit ν (2^i)
  have hs : 1 ≤ (2:ℕ)^i := one_le_pow₀ one_le_two
  have hΓ : 0 < Γ := Mesh.unit_pos hν hs
  have hT : 0 < τ/Γ := div_pos hτ hΓ
  have hg := twoPoint_nonneg hν (b.val-a.val)
  have hi : 2^i ≤ R := (pow_le_pow_right₀ one_le_two (Nat.le_add_right i d)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (ambient g hr))
  have hv := fun z hz => inside g hs (room g hd hr) (z := z) hz
  have hn := outside g hr ha hb
  have hp (z) (hz : z ∈ centers g (2^i)) :=
    p i (corner (2^i) z) f hf (hv z hz) a b
      (fun h => hn.1 (hv z hz h)) (fun h => hn.2 (hv z hz h)) (τ/Γ) hT.le
  have hu := sum_le_sum hp
  rw [← mul_sum,← mul_sum] at hu
  have he := penalty_sum μ (clock f) hv
    (fun x _ => region_overlap _ hs x) hL.le hT m (h g a b f hf hr ha hb hy)
  have hx := count_laplace g hs ha hb (clock f) hT.le
  apply normalize (by positivity) hg hk.le hC.le hτ hΓ (centers_card g hi)
  have hy' := (mul_le_mul_of_nonneg_left hx hΓ.le).trans
    (hu.trans (mul_le_mul_of_nonneg_left he hk.le))
  rwa [div_right_comm τ Γ 2] at hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
end
