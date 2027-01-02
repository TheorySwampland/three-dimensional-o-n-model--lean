module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Slope
import Mathlib.Tactic.Abel

/-! The derivative of the interpolated update is the actual outgoing signed row. The highest input appears only in the linear term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset Reference
open Actual
open Actual.Update.Power (Pair Form extract update update_form)
open Actual.Jet (curve point layers)
open Actual.Ancestor Advance Marginal.Field
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x)

open WordJet PowerSeries
variable {κ : ℝ} {u : ℕ → Letters A} (hκ : 0 < κ)
    (hu : ∀ i, Lower (u i) κ) (Y : Jet.Field u) (F : Jet.Law A s)
    (V : Jet.Field u) (T : Jet.Law A s) (i : ℕ)

local notation "p₀" => positive (hu i) hκ
local notation "p₁" => positive (hu (i+1)) hκ
local notation "a" => point hκ hu Y F i
local notation "b" => point hκ hu V T i

private theorem split (g : ℕ → Pair A s) (n : ℕ) :
    (∑ d ∈ range (n+1), extract ((n+1)^2) (n+1)
      (fun t => update hc hp hq s d (curve g (n+1) t))) =
    update hc hp hq s 0 (g n) + ∑ d ∈ range n, extract ((n+1)^2) (n+1)
      (fun t => update hc hp hq s (d+1) (curve g n t)) := by
  rw [sum_range_succ',add_comm]
  unfold curve
  rw [linear_last (update_form hc hp hq s 0)]
  refine congrArg (_ + ·) (sum_congr rfl fun d hd => ?_)
  exact omit_last (update_form hc hp hq s (d+1)) (by omega)
    (Nat.succ_le_succ (mem_range.mp hd)) g

theorem lower (f : Reverse.Test A s) (n : ℕ) :
    HasDerivAt (fun r : ℝ => (∑ d ∈ range n, extract ((n+1)^2) (n+1)
      (fun t => update hc p₀ p₁ s (d+1) (curve (mix a b r) n t))).2 f)
    ((Potential.source hc hκ hu Y F V T n i).2 f) 0 := by
  have hQ (d) := Potential.direction_form hc p₀ p₁ s (d+1)
  have hv (d) := Potential.Perturb.marked_smul (s := s) hc p₀ p₁ (d+1)
  have he := Potential.Perturb.comparison hQ hv a b n
  change _ = Potential.source hc hκ hu Y F V T n i at he
  rw [← he]
  simp only [Prod.snd_sum,LinearMap.sum_apply]
  exact HasDerivAt.fun_sum fun d _ => extract_marked hc p₀ p₁ a b f (d+1) n

set_option maxHeartbeats 1200000 in
theorem equation (ht : K.push (u i) = u (i+1)) (f : Reverse.Test A s) (n : ℕ)
    (he : Interior.defect hc hκ hu (T n) (layers hκ hu V n) i =
      (Potential.source hc hκ hu Y F V T n i).2) :
    HasDerivAt (fun r : ℝ => coeff (n+1)
      (Advance.weighted (Update.average p₁ s) (fun j => (mix a b r j).2)
        (Potential.Posterior.projection hc p₀ (mix a b r) (le_refl s) (fun z => C (f z)))))
      (T n i f) 0 := by
  have hh := (first hc p₀ p₁ (a n) (b n) f).add
    (lower hc hκ hu Y F V T i f n)
  have e : (update hc p₀ p₁ s 0 (b n)).2 f +
      (Potential.source hc hκ hu Y F V T n i).2 f = T n i f := by
    rw [Advance.linear hc hκ hu V T i ht n,← he,Interior.defect,
      LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sub_apply]
    abel
  rw [e] at hh
  simp_rw [Advance.formula hc p₀ p₁ ht,split hc p₀ p₁,Prod.snd_add,LinearMap.add_apply]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
