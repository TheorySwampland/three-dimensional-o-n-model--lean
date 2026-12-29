module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Linear
import Mathlib.Tactic.Linarith

/-! Put all the letter increments on one physical sphere.
The coefficients of a common finite table are recovered by
averaging on its positive atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ}

open MeasureTheory Stress
open Stress.Insertion.Radial (flow)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Orbit (source)
open Finset

variable (v)

private theorem compare {r R : Spacing} {H Y : Field 2 → ℝ}
    (h : Annulus.Local r H) (g : Annulus.Local R Y) (he : H = Y) (hr : r.val ≤ R.val) :
    g.read v.system =
      flow (magneticExtension (normalizedKernel Q)) Δ (r.val / R.val) (h.read v.system) := by
  subst Y
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  exact h.nested v.system (R := R) (t := t) (mul_div_cancel₀ _ R.property.ne').symm
    ((div_le_one R.property).mpr hr)


theorem read_sum {N : ℕ} (f : (↥(box N) → A) → ℝ) (g : ℕ → (↥(box N) → A) → ℝ)
    (hf : ∀ y, f y = ∑ n ∈ range (N+1), g n y) :
    (v.cylinder f).read v.system =
      ∑ n ∈ range (N+1), (v.cylinder (g n)).read v.system := by
  simp only [Annulus.Local.read,← map_sum]
  apply congrArg (Radial.inward v.system 0 (Model.ball N))
  apply Subtype.ext
  rw [Submodule.coe_sum]
  apply Lp.ext
  refine ((v.cylinder f).represents v.system).trans
    (Filter.EventuallyEq.trans ?_ (Lp.coeFn_finsetSum _ _).symm)
  have ha : ∀ᵐ ω ∂(normalizedLaw Q).toMeasure, ∀ n,
      ((v.cylinder (g n)).vector v.system).val ω = mean v.W N (g n) ω :=
    ae_all_iff.mpr fun n => (v.cylinder _).represents _
  filter_upwards [ha] with ω hω
  rw [Finset.sum_apply]
  simp only [hω,mean,hf,Finset.sum_mul]
  rw [sum_comm]

theorem enlarge {N : ℕ} (x : regular v.fixed) (f : (↥(box N) → A) → ℝ)
    (hf : (∑ n ∈ range (N+1), (piece x n).val) =
      (Hilbert.tests v.q).expand (box N) f)
    (a : ∀ n, (↥(box n) → A) → ℝ)
    (ha : ∀ n, (piece x n).val = (Hilbert.tests v.q).expand (box n) (a n)) :
    (v.cylinder f).read v.system = ∑ n ∈ range (N+1),
      flow (magneticExtension (normalizedKernel Q)) Δ ((Model.ball n).val / (Model.ball N).val)
        ((v.cylinder (a n)).read v.system) := by
  let g := fun n y => (source v.fixed).average (box N) y (piece x n).val
  have he (y : ↥(box N) → A) : f y = ∑ n ∈ range (N+1), g n y := by
    unfold g
    rw [← map_sum,hf]
    exact ((source v.fixed).average_expand (Subset.refl _) f y).symm
  rw [read_sum v f g he]
  refine sum_congr rfl fun n hn => ?_
  have hu : n ≤ N := mem_range_succ_iff.mp hn
  have ht : box n ⊆ box N := cubes.increase (Nat.succ_le_succ hu)
  have hv : mean v.W n (a n) = mean v.W N (g n) := by
    apply mean_refine v.W ht
    intro y
    unfold g
    rw [ha]
    exact (source v.fixed).average_expand ht _ _
  apply compare v _ _ hv
  change 2*((n:ℝ)+1) ≤ 2*((N:ℝ)+1)
  linarith only [(show (n:ℝ) ≤ N by exact_mod_cast hu)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
