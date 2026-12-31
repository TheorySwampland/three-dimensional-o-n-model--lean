module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Insert the scalar density at a point of a diagram. The insertion is a sum
over arms of marked spheres which end in an inner template, minus the
product with its vacuum value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Topology

theorem Weight.mul_one {P : Type*} [MeasurableSpace P] (a : Weight P) : a.mul Weight.one = a := by
  have h₁ : (fun p : P => a.amp p * 1) = a.amp := funext fun _ => _root_.mul_one _
  have h₂ : (fun p : P => a.size p + 0) = a.size := funext fun _ => add_zero _
  unfold Weight.mul Weight.one
  simp only [h₁,h₂]

/-- Multiply a quantity by one without weight. -/
def Symbol.weigh {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b} {P : Type*} [MeasurableSpace P]
    (S T : Symbol C hb o P) (hT : T.weight = Weight.one) : Symbol C hb o P :=
  { S.mul T with
    weight := S.weight
    eval := by
      have h : (S.mul T).weight = S.weight := by
        change S.weight.mul T.weight = _
        rw [hT,Weight.mul_one]
      exact h ▸ (S.mul T).eval }

namespace Frame

variable {κ : Type*} (F : Frame κ) {r : ℕ} {o : F.Tables}

/-- The weight of a diagram. -/
def diagram : Weight Family := Weight.diagram F.ratio.val F.cost F.ratio.property F.cost_pos

section

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- The dual matrix applied to the column of the marginal vectors. -/
def column (D : F.Quantity o (κ × κ)) (hD : D.weight = Weight.one)
    (S : F.Quantity o (Unknown κ r)) (hS : S.weight = Weight.one) : F.Quantity o (κ × Fin r) :=
  Symbol.sum (fun j : κ => (D.pull (fun q : κ × Fin r => (q.1,j)) .of_discrete).times
    (S.pull (fun q => .inl (j,q.2)) .of_discrete) (Symbol.pull_one hD _ _)
      (Symbol.pull_one hS _ _)) Weight.one fun _ => rfl

/-- The coefficients of the inner words in the image of a column. -/
def charge {ι : Type*} [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Countable ι]
    (S : F.Quantity o (κ × ι)) (hS : S.weight = Weight.one) :
    F.Quantity o (Fin F.ends.count × ι) :=
  Symbol.sum (fun i : κ => (S.pull (fun q : Fin F.ends.count × ι => (i,q.2)) .of_discrete).times
    (Symbol.constant (fun q => F.ends.right i q.1) .of_discrete
      (K := ∑ w, ‖F.ends.right i w‖) fun q =>
        Finset.single_le_sum (f := fun w => ‖F.ends.right i w‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ q.1)) (Symbol.pull_one hS _ _) rfl) Weight.one fun _ => rfl

end

/-- A diagram, a sphere at the new point and a marginal direction. -/
abbrev Place (r : ℕ) := Family × (Sphere × Fin r)

/-- The weight through all stages of an opening includes the new sphere. -/
def placed (r : ℕ) : Weight (Place r) :=
  F.diagram.pull (fun p => pad p.1 p.2.1)
    (measurable_pad.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- The compensated factor of an arm. -/
def swell (j : ℕ) : ℝ := 2^j * F.ratio.val^(3*(j+1))

theorem measurable_swell {P : Type*} [MeasurableSpace P] :
    Measurable fun p : P × ℕ => F.swell p.2 :=
  (measurable_from_nat (f := F.swell)).comp measurable_snd

/-- The arm at the new point. -/
def limb (w : Fin F.ends.count) (p : Place r × ℕ) : Family :=
  arm F.ratio F.ends.unit (F.ends.inner w) p.1.2.1 p.2

theorem measurable_limb (w : Fin F.ends.count) : Measurable (F.limb (r := r) w) := by
  have h : Measurable fun p : Place r × ℕ => (p.1.2.1,p.2) :=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  exact (measurable_arm F.ratio F.ends.unit (F.ends.inner w)).comp h

/-- The diagram with an arm, or minus the product of both values. -/
def grown (w : Fin F.ends.count) : Bool → F.Quantity o (Place r × ℕ)
  | true => F.scale (F.read o (fun p => join p.1.1 (F.limb w p))
      (measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk (F.measurable_limb w))))
      ((F.placed r).pull Prod.fst measurable_fst)
      (fun p => F.swell p.2) F.measurable_swell
  | false => F.scale ((F.read o (fun p => p.1.1) (measurable_fst.comp measurable_fst)).mul
      (F.read o (F.limb w) (F.measurable_limb w)))
      ((F.placed r).pull Prod.fst measurable_fst)
      (fun p => -F.swell p.2) F.measurable_swell.neg

theorem half_integrable : Integrable (fun j : ℕ => ((1/2:ℝ))^j) Measure.count := by
  refine integrable_count_iff.mpr ?_
  simp only [norm_pow]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem half_integral : ∫ j : ℕ, |((1/2:ℝ))^j| ∂Measure.count ≤ 2 := by
  have h (j : ℕ) : |((1/2:ℝ))^j| = (1/2)^j := abs_of_nonneg (by positivity)
  simp only [h]
  rw [integral_countable half_integrable]
  have h₂ (j : ℕ) : (Measure.count : Measure ℕ).real {j} • ((1/2:ℝ))^j = (1/2)^j := by
    rw [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  simp only [h₂]
  rw [tsum_geometric_two]

/-- The scalar density at a new point, in units of the sphere around it. -/
def insert (S : F.Quantity o (Fin F.ends.count × Fin r)) (hS : S.weight = Weight.one) :
    F.Quantity o (Place r) :=
  Symbol.integral (Measure.count : Measure ℕ)
    (Symbol.sum (fun q : Fin F.ends.count × Bool => (F.grown q.1 q.2).weigh
      (S.pull (fun p : Place r × ℕ => (q.1,p.1.2.2)) (measurable_const.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))) (Symbol.pull_one hS _ _))
      ((F.placed r).pull Prod.fst measurable_fst)
      (by rintro ⟨w,k⟩; cases k <;> rfl))
    (F.placed r) rfl (fun p => (1/2)^p.2)
    ((measurable_from_nat (f := fun j : ℕ => ((1/2:ℝ))^j)).comp measurable_snd) zero_le_two
    (fun _ => half_integrable) fun _ => half_integral

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
