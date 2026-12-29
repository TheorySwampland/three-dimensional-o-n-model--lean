module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Limit
import Mathlib.Tactic.Positivity

/-! Cut all letters at one common height. Applying convergence to
the doubled word controls the norms of the whole vacuum vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Margin
open Critical.Vacuum (moment)
open QFTInfra.WightmanAxiom
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

theorem level_pos (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity

theorem level_top : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

namespace Traces

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Traces hm) {C : ℂ → space Q →L[ℂ] space Q} (h : Clock C (vacuum Q))

def product (n : ℕ) (w : List Letter) : space Q →L[ℂ] space Q :=
  (w.map fun b => T.pulse h b (level_pos n)).prod

theorem product_nil (n : ℕ) : T.product h n [] = 1 := rfl

theorem product_cons (n : ℕ) (b : Letter) (w : List Letter) :
    T.product h n (b :: w) = T.pulse h b (level_pos n) * T.product h n w := rfl

theorem product_append (n : ℕ) (u v : List Letter) :
    T.product h n (u ++ v) = T.product h n u * T.product h n v := by
  rw [product,List.map_append,List.prod_append]
  rfl

theorem product_star (n : ℕ) (w : List Letter) :
    star (T.product h n w) = T.product h n w.reverse := by
  induction w with
  | nil => exact ContinuousLinearMap.adjoint_one
  | cons b w ih =>
    have he : star (T.product h n (b :: w)) =
        star (T.product h n w) * star (T.pulse h b (level_pos n)) :=
      ContinuousLinearMap.adjoint_comp _ _
    rw [he,(T.pulse_self h _ _).star_eq,ih,List.reverse_cons,product_append]
    rfl

end Traces

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)


variable {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (T : Traces hM.1)

local notation "C" => clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ hq h₂ hy hd

theorem Traces.product_limit (w : List Letter) :
    Tendsto (fun n => ⟪vacuum Q,T.product H n w (vacuum Q)⟫_ℂ)
      atTop (𝓝 (moment W (w.map Letter.entry))) := by
  have hlim := T.word_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd
    w.get (fun n _ => (n:ℝ)+1) (fun n _ => level_pos n)
    (fun n _ => le_add_of_nonneg_left (Nat.cast_nonneg n)) (fun _ => level_top)
  rw [← List.ofFn_get w]
  simpa only [Traces.product,List.map_ofFn,Function.comp_def] using hlim

theorem Traces.product_norm_limit (w : List Letter) :
    Tendsto (fun n => ‖T.product H n w (vacuum Q)‖)
      atTop (𝓝 (Real.sqrt (moment W ((w.reverse ++ w).map Letter.entry)).re)) := by
  have hlim := T.product_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd
    (w.reverse ++ w)
  refine ((Complex.continuous_re.tendsto _).comp hlim).sqrt.congr fun n => ?_
  rw [Function.comp_apply,T.product_append,← T.product_star,ContinuousLinearMap.star_eq_adjoint,
    mul_apply_eq_comp,ContinuousLinearMap.adjoint_inner_right]
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
