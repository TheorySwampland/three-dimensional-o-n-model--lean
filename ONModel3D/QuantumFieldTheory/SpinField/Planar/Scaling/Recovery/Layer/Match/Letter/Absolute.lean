module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absolute mean error of a single realized signal. The target
can depend on the actual spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open MeasureTheory StatisticalMechanics
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
open Band.Tree (combine grouped)
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {l m : ℕ} {S : Sensor A c l}
    {H : Fin 2 → A → ℝ} {F : Fin 2 → Ω → ℝ} {π : State}
    {i : Site} {v : Ω → ℝ} {z ε : ℝ} {w : Site → ℝ} {j : Fin 2}

def error (S : Sensor A c l) (i : Site) (f : A → ℝ) (v : Ω → ℝ) (σ : Ω) :=
  (S.read σ i).mean fun a => |f a - v σ|

theorem integrable_error (S : Sensor A c l) (π : State) (i : Site)
    (f : A → ℝ) (hv : Integrable v π.toMeasure) :
    Integrable (error S i f v) π.toMeasure := by
  refine integrable_finsetSum _ fun a _ => ?_
  have hi := ((integrable_const (f a)).sub hv).abs
  refine hi.mono' ((S.measurable i a).aestronglyMeasurable.mul hi.1) ?_
  refine ae_of_all _ fun σ => ?_
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_mul,abs_abs,
    abs_of_pos ((S.read σ i).positive a)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((S.read σ i).le_one a)

private theorem absolute_bound (p : Law A) (f : A → ℝ) (d : ℝ) :
    2*ε*p.mean (fun x => |f x-d|) ≤ p.mean (fun x => (f x-d)^2) + ε^2 := by
  rw [← p.mean_const_mul,← p.mean_const (ε^2),← p.mean_add]
  exact p.mean_mono fun x => by
    linarith only [sq_nonneg (|f x-d|-ε),sq_abs (f x-d)]

theorem Marker.absolute (h : Marker S H F) (he : 0 < ε)
    (hf : ∀ j, Continuous (F j)) (hv : Continuous v)
    (hnoise : 8 * (∑ d : ↥(box m), (w d.val * z)^2) ≤ ε^2 / 2)
    (happrox : (∫ σ, (coarse (center c (combine m l) i) l m z F w j σ - v σ)^2
      ∂π.toMeasure) ≤ ε^2/4) :
    (∫ σ, error (grouped S m) i (reading m H z w j) v σ ∂π.toMeasure) ≤ ε := by
  let f := reading m H z w j
  let G := coarse (center c (combine m l) i) l m z F w j
  have hg : Continuous G := continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_const.mul ((hf j).comp (continuous_shift _)))
  have hi : Integrable (fun σ => 2 * (G σ - v σ)^2) π.toMeasure :=
    (((hg.sub hv).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have hj := integrable_error (grouped S m) π i f
    (hv.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hu (σ : Ω) :
      2*ε*error (grouped S m) i f v σ ≤ ε^2/2 + 2*(G σ-v σ)^2 + ε^2 :=
    (absolute_bound _ f (v σ)).trans
      (add_le_add ((h.variance m σ z i w j (v σ)).trans (add_le_add hnoise le_rfl)) le_rfl)
  have hw := integral_mono (hj.const_mul (2*ε))
    (((integrable_const (ε^2/2)).add hi).add (integrable_const (ε^2))) hu
  rw [integral_add' ((integrable_const (ε^2/2)).add hi) (integrable_const (ε^2)),
    integral_add' (integrable_const (ε^2/2)) hi] at hw
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at hw
  change (∫ σ, error (grouped S m) i f v σ ∂π.toMeasure) ≤ ε
  change (∫ σ, (G σ - v σ)^2 ∂π.toMeasure) ≤ ε^2/4 at happrox
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by positivity)
  linarith only [hw,happrox]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
