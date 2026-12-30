module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.History

/-! Take the difference with a variable multiplier on bounded lines before or after sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ Filter
open BoundedContinuousFunction
open scoped Topology

section
variable {E G X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]

def delta (a : ℝ) (x : Line E) : Line E := Line.move (-1) 1 x - a • x

theorem delta_apply (a : ℝ) (x : Line E) (n : ℤ) :
    delta a x n = x (n+1) - a • x n := by
  change x (n- -1) - a • x n = _
  rw [sub_neg_eq_add]

theorem delta_analytic {x : X → Line E} {a : X → ℝ}
    (ha : AnalyticAt ℝ a 0) (hx : AnalyticAt ℝ x 0) :
    AnalyticAt ℝ (fun z => delta (a z) (x z)) 0 :=
  (((Line.move (-1) (1 : E →L[ℝ] E)).analyticAt _).comp hx).sub (ha.smul hx)

theorem delta_map {T : Line E →L[ℝ] Line G}
    (hT : ∀ x, T (Line.move (-1) 1 x) = Line.move (-1) 1 (T x)) (a : ℝ) (x : Line E) :
    T (delta a x) = delta a (T x) := by
  rw [delta,delta,map_sub,hT,map_smul]

end

namespace Grid

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ) {a : (ι → ℝ) → ℝ}
local notation "Z" => (ι → ℝ)
local notation "V" => (κ → ℝ)

theorem rows_delta {x : Z → Line V} (ha : AnalyticAt ℝ a 0) (hx : AnalyticAt ℝ x 0) :
    rows F M (fun z => delta (a z) (x z)) =
      difference (sample F M a) (rows F M x) := by
  funext n i
  simp only [rows,vector,difference,delta_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [sub F M (g := fun z => a z * x z n i) (index_analytic (entry_analytic hx (n+1)) i)
    (ha.mul (index_analytic (entry_analytic hx n) i)),
    sample_mul F M ha (index_analytic (entry_analytic hx n) i)]

theorem scalar_delta {x : Z → Line ℝ} (ha : AnalyticAt ℝ a 0) (hx : AnalyticAt ℝ x 0) :
    scalar F M (fun z => delta (a z) (x z)) =
      difference (sample F M a) (scalar F M x) := by
  funext n
  simp only [scalar,difference,delta_apply,smul_eq_mul]
  rw [sub F M (g := fun z => a z * x z n) (entry_analytic hx (n+1)) (ha.mul (entry_analytic hx n)),
    sample_mul F M ha (entry_analytic hx n)]

theorem rows_sub {x y : Z → Line V} (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0) :
    rows F M (fun z => x z - y z) = rows F M x - rows F M y := by
  funext n i
  exact sub F M (index_analytic (entry_analytic hx n) i) (index_analytic (entry_analytic hy n) i)

theorem scalar_add {x y : Z → Line ℝ} (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0) :
    scalar F M (fun z => x z + y z) = scalar F M x + scalar F M y := by
  funext n
  exact add F M (entry_analytic hx n) (entry_analytic hy n)

theorem rows_congr {x y : Z → Line V} (he : x =ᶠ[𝓝 0] y) : rows F M x = rows F M y := by
  funext n i
  apply congr
  filter_upwards [he] with z hz
  rw [hz]

theorem scalar_congr {x y : Z → Line ℝ} (he : x =ᶠ[𝓝 0] y) : scalar F M x = scalar F M y := by
  funext n
  apply congr
  filter_upwards [he] with z hz
  rw [hz]

set_option maxHeartbeats 700000 in
theorem through {x y : Z → Line V} {L : Z → Line V →L[ℝ] Line ℝ}
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0) (he : rows F M x = rows F M y)
    (hL : AnalyticAt ℝ L 0) :
    scalar F M (fun z => L z (x z)) = scalar F M (fun z => L z (y z)) := by
  funext n
  let e : Line ℝ →L[ℝ] ℝ := evalCLM ℝ n
  have ha : AnalyticAt ℝ (fun z => e.comp (L z)) 0 :=
    ((ContinuousLinearMap.compL ℝ (Line V) (Line ℝ) ℝ e).analyticAt _).comp hL
  exact observe F M (L := fun z => e.comp (L z)) hx hy he ha

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
