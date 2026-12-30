module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Erase.Price
import Mathlib.Tactic.Linarith

/-! Choice of the gain before the marker frequency.
The intrinsic signal errors are independent of the number of layers.
After the small transition cube is fixed, its volume can enter the
calibration precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory Filter StatisticalMechanics
open Recovery.Letter
open Recovery.Letter.Piece (Row slope)
open Ladder.Cross (Layout)
open Degrade (span)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r N : ℕ}
    {ε d m b : ℝ} {X : Layout ν ε q r m} {e : Tag.Gain}

def target (X : Layout ν ε q r m) := min (X.D.test.τ/2) (X.upper.δ/2)

def loss (q r : ℕ) (m x : ℝ) :=
  slope q r m * ((x + 2 * Real.sqrt x) * Fintype.card (Row q r × Fin 2))

structure Budget (X : Layout ν ε q r m) (d : ℝ) (e : Tag.Gain) : Prop where
  margin : 4*e.val < d
  main : 4*e.val < X.root.δ/2
  base : (box 1).card * (4*e.val) < X.bottom.δ
  lower : loss q r m e.val < X.D.test.τ/2
  upper : Survey.price q r m e.val < target X

private theorem small (f : ℝ → ℝ) (hf : Continuous f) (h : f 0 < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x < b :=
  ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const h

private theorem gain {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] (0:ℝ), p x) :
    ∃ e : Tag.Gain, p e.val := by
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have ht := small (fun x => x) continuous_id (half_pos one_pos)
  obtain ⟨x,hx,hu,hv⟩ := (hp.and (ht.and h)).exists
  exact ⟨⟨x,hx,hu⟩,hv⟩

theorem budget (X : Layout ν ε q r m) (hd : 0 < d) : ∃ e : Tag.Gain, Budget X d e := by
  have hu : 0 < target X := lt_min (half_pos X.D.test.reserve) (half_pos X.upper.positive)
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), 4*x < d ∧ 4*x < X.root.δ/2 ∧
      (box 1).card * (4*x) < X.bottom.δ ∧ loss q r m x < X.D.test.τ/2 ∧
      Survey.price q r m x < target X := by
    refine (small _ (continuous_const.mul continuous_id) (by simpa using hd)).and ?_
    refine (small _ (continuous_const.mul continuous_id)
      (by simpa using half_pos X.root.positive)).and ?_
    refine (small _ (continuous_const.mul (continuous_const.mul continuous_id))
      (by simpa using X.bottom.positive)).and ?_
    refine (small _ (continuous_const.mul ((continuous_id.add
      (continuous_const.mul Real.continuous_sqrt)).mul continuous_const))
      (by simpa [loss] using half_pos X.D.test.reserve)).and ?_
    exact small _ (continuous_const.mul (continuous_const.mul continuous_id))
      (by simpa [Survey.price] using hu)
  obtain ⟨e,h₁,h₂,h₃,h₄,h₅⟩ := gain he
  exact ⟨e,h₁,h₂,h₃,h₄,h₅⟩

structure Precision (X : Layout ν ε q r m) (N : ℕ) (e : Tag.Gain) (d b : ℝ) : Prop where
  margin : b + (4*e.val+b) ≤ d
  main : b + (4*e.val+b) ≤ X.root.δ/2
  base : (box 1).card * (b + (4*e.val+b)) ≤ X.bottom.δ
  local_cost : (box (span 1 N)).card * (b+(b+b)) ≤ X.upper.δ/4

theorem Budget.precision (h : Budget X d e) (N : ℕ) :
    ∃ b > (0:ℝ), Precision X N e d b := by
  let f (x : ℝ) := x+(4*e.val+x)
  have hf : Continuous f := continuous_id.add (continuous_const.add continuous_id)
  have hg := small (b := d) f hf (by simpa [f] using h.margin)
  have hu := small (b := X.root.δ/2) f hf (by simpa [f] using h.main)
  have hv := small (b := X.bottom.δ) (fun x => (box 1).card * f x) (continuous_const.mul hf)
    (by simpa [f] using h.base)
  have hw := small (b := X.upper.δ/4) (fun x => (box (span 1 N)).card * (x+(x+x)))
    (continuous_const.mul (continuous_id.add (continuous_id.add continuous_id)))
    (by simp [X.upper.positive])
  obtain ⟨v,h₁,h₂,h₃,h₄⟩ := gain (hg.and (hu.and (hv.and hw)))
  exact ⟨v.val,v.pos,h₁.le,h₂.le,h₃.le,h₄.le⟩

private theorem capacity (N : ℕ) (f : ℕ → ℝ) (h : b < d) :
    ∃ u : Tag.Gain, ∀ i ≤ N, u.val * f i + b ≤ d := by
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i : Fin (N+1), x * f i + b < d :=
    Filter.eventually_all.mpr fun i => small _
      ((continuous_id.mul continuous_const).add continuous_const) (by simpa using h)
  obtain ⟨u,hu⟩ := gain he
  exact ⟨u,fun i hi => (hu ⟨i,Nat.lt_succ_of_le hi⟩).le⟩

theorem Budget.front (h : Budget X d e) (N : ℕ) :
    ∃ u : Tag.Gain, ∀ i ≤ N, Erase.price e q r i m u.val e.val ≤ X.D.test.τ/2 := by
  obtain ⟨u,hu⟩ := capacity N
    (fun i => 100^(i+1)*Erase.volumeCost q r (span 1 i)) h.lower
  exact ⟨u,fun i hi => by rw [Erase.price,mul_assoc]; exact hu i hi⟩

theorem Budget.back (h : Budget X d e) (j : ℕ) (M : ℝ) :
    ∃ v : Tag.Gain, ∀ i ≤ j, v.val*(100^i*M) + Survey.price q r m e.val ≤ target X :=
  capacity j (fun i => 100^i*M) h.upper

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
