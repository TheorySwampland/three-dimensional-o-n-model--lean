module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Quantities which are computed from the values of diagrams by readings,
products, sums and integrals. Each of them has a formula without the
width, a weight, and an analytic dependence on the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open scoped Topology

variable {P Q Y : Type*} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace Y]

variable {A B b C : ℝ}

/-- A quantity which is computed from the values of diagrams. The formula
does not know the width. Relative to its weight the quantity is a bounded
function, which depends analytically on the table. -/
structure Symbol (C : ℝ) (hb : 0 < b) (o : Sheet A B b) (P : Type*) [MeasurableSpace P] where
  weight : Weight P
  form : (Family → ℝ) → P → ℝ
  map : Sheet A B b → Table.Map (Wide × P)
  analytic : AnalyticAt ℝ map o
  eval : ∀ᶠ T in 𝓝 o, ∀ u p, map T (u,p) * weight.level u p = form (value C hb T u.width) p

namespace Symbol

variable {hb : 0 < b} {o : Sheet A B b}

/-- The value of a diagram which depends on a parameter. -/
def diagram (hB : 0 < B) (hC : 0 < C) (σ : P → Family) (hσ : Measurable σ) : Symbol C hb o P :=
  let s : Site B C 1 (Wide × P) :=
    { width := fun p => p.1.width
      family := fun p => σ p.2
      factor := fun p => (load B C p.1.width.val (σ p.2))⁻¹
      width_measurable := Wide.measurable_width.comp measurable_fst
      family_measurable := hσ.comp measurable_snd
      factor_measurable := ((measurable_load B C).comp ((Width.measurable_val.comp
        (Wide.measurable_width.comp measurable_fst)).prodMk (hσ.comp measurable_snd))).inv
      nonneg := zero_le_one
      positive := fun p => p.1.nonneg
      pays := fun p => by
        have h := load_pos hB hC p.1.width.val (σ p.2)
        rw [abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne'] }
  { weight := (Weight.diagram B C hB hC).pull σ hσ
    form := fun V p => V (σ p)
    map := s.read hB hC hb
    analytic := s.read_analytic hB hC hb o
    eval := .of_forall fun T u p => by
      rw [Site.read_apply]
      change (load B C u.width.val (σ p))⁻¹ * _ * load B C u.width.val (σ p) = _
      have h := (load_pos hB hC u.width.val (σ p)).ne'
      field_simp
      rfl }

/-- Read a quantity at a measurable place. -/
def pull (S : Symbol C hb o Q) (σ : P → Q) (hσ : Measurable σ) : Symbol C hb o P :=
  let L := pullback (fun p : Wide × P => (p.1,σ p.2)) (measurable_fst.prodMk (hσ.comp measurable_snd))
    (fun _ => 1) measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le
  { weight := S.weight.pull σ hσ
    form := fun V p => S.form V (σ p)
    map := fun T => L (S.map T)
    analytic := (L.analyticAt _).comp S.analytic
    eval := S.eval.mono fun T h u p => by
      change 1 * S.map T (u,σ p) * S.weight.level u (σ p) = _
      rw [one_mul,h] }

/-- Multiply by a factor and change the weight. The factor is dropped where
it does not pay. -/
def rescale (S : Symbol C hb o P) (c : Weight P) (m : P → ℝ) (hm : Measurable m) {K : ℝ}
    (hK : 0 ≤ K) : Symbol C hb o P :=
  let L := pullback (id : Wide × P → Wide × P) measurable_id
    (fun p => Weight.trim S.weight c m K p.2 * (S.weight.level p.1 p.2 / c.level p.1 p.2))
    (((Weight.measurable_trim S.weight c hm K).comp measurable_snd).mul
      (S.weight.measurable_level.div c.measurable_level)) hK fun p => Weight.trim_level S.weight c m hK p.1 p.2
  { weight := c
    form := fun V p => Weight.trim S.weight c m K p * S.form V p
    map := fun T => L (S.map T)
    analytic := (L.analyticAt _).comp S.analytic
    eval := S.eval.mono fun T h u p => by
      change Weight.trim S.weight c m K p * (S.weight.level u p / c.level u p) * S.map T (u,p) * c.level u p = _
      rw [← h]
      have := (c.level_pos u p).ne'
      field_simp }

/-- The product of two quantities. -/
def mul (S T : Symbol C hb o P) : Symbol C hb o P where
  weight := S.weight.mul T.weight
  form V p := S.form V p * T.form V p
  map x := times (S.map x) (T.map x)
  analytic := analytic_apply (((times (P := Wide × P)).analyticAt _).comp S.analytic) T.analytic
  eval := by
    filter_upwards [S.eval,T.eval] with x h₁ h₂ u p
    change S.map x (u,p) * T.map x (u,p) * (S.weight.mul T.weight).level u p = _
    rw [Weight.mul_level,← h₁,← h₂]
    ring

/-- The sum of finitely many quantities with one common weight. -/
def sum {κ : Type*} [Fintype κ] (S : κ → Symbol C hb o P) (c : Weight P)
    (h : ∀ i, (S i).weight = c) : Symbol C hb o P where
  weight := c
  form V p := ∑ i, (S i).form V p
  map x := ∑ i, (S i).map x
  analytic := Finset.analyticAt_fun_sum _ fun i _ => (S i).analytic
  eval := by
    filter_upwards [eventually_all.mpr fun i => (S i).eval] with x hx u p
    have he : (∑ i, (S i).map x) (u,p) = ∑ i, (S i).map x (u,p) :=
      map_sum (Table.eval (u,p)) _ _
    refine (congrArg (· * c.level u p) he).trans ((Finset.sum_mul _ _ _).trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hx i u p,h i]

/-- Integrate over one variable. The weight does not depend on it. -/
def integral (μ : Measure Y) [SFinite μ] (S : Symbol C hb o (P × Y)) (c : Weight P)
    (h : S.weight = c.pull Prod.fst measurable_fst) (g : P × Y → ℝ) (hg : Measurable g) {K : ℝ}
    (hK : 0 ≤ K) (hi : ∀ p, Integrable (fun y => g (p,y)) μ) (hk : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ K) :
    Symbol C hb o P :=
  let r : (Wide × P) × Y → Wide × (P × Y) := fun q => (q.1.1,(q.1.2,q.2))
  have hr : Measurable r := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let L := (fiber (P := Wide × P) μ (fun q => g (q.1.2,q.2))
      (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hK (fun p => hi p.2)
        fun p => hk p.2).comp
    (pullback r hr (fun _ => 1) measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le)
  { weight := c
    form := fun V p => ∫ y, g (p,y) * S.form V (p,y) ∂μ
    map := fun T => L (S.map T)
    analytic := (L.analyticAt _).comp S.analytic
    eval := S.eval.mono fun T hT u p => by
      change (∫ y, g (p,y) * (1 * S.map T (u,(p,y))) ∂μ) * c.level u p = _
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have h₁ := hT u (p,y)
      rw [h] at h₁
      change S.map T (u,(p,y)) * c.level u p = _ at h₁
      change g (p,y) * (1 * S.map T (u,(p,y))) * c.level u p = g (p,y) * S.form _ (p,y)
      rw [← h₁]
      ring }

end Symbol

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
