module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Template
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Budget
import Mathlib.Tactic.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Motor

@[expose] public section
noncomputable section

/-! Moving the separator and shrinking the final marked point cost
fixed amounts. The inward chain itself costs exactly one logarithm
of the long period per step. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (Rooted Hulled Tuning pad clearance resize)
open Network.Flow.Frame (wrap shellsOnly)

variable {N : Tuning κ} {p : Hulled} {q : Sphere} {y : Point 2} {n a : ℕ} {R : ℝ}

variable {z : Rooted}

def inward (F : Frame κ) (N : Tuning κ) :=
  |log (F.finer N.core).val| + |log (F.finer N.soft).val|

def rootHeight (F : Frame κ) (z : Rooted) := height F (pad z.1 z.2.1)

theorem measurable_rootHeight (F : Frame κ) : Measurable (rootHeight F) :=
  (measurable_height F).comp (Flow.measurable_pad.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem box_husk (F : Frame κ) (N : Tuning κ) (z : Rooted) (n : ℕ) :
    Boxed (inward F N + rootHeight F z + n * log F.ratio.val) z.2.1.1 (F.husk N (z,n)) := by
  have h₁ := abs_nonneg (log (F.finer N.core).val)
  have h₂ := abs_nonneg (log (F.finer N.soft).val)
  have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.log_nonneg F.ratio_ge)
  let q := z.2.1
  have hq : Fits (rootHeight F z) q := fits_pad F z.1 q
  have hw : Boxed (rootHeight F z) q.1 z.1 := boxed_pad F z.1 q
  have hr := (((hq.resize (F.finer N.core)).sink F n).ring n)
  have ht := (((hq.sink F n).resize (F.finer N.soft)).leaf z.2.2)
  unfold inward
  refine (hw.mono ?_).join ((hr.mono ?_).join (ht.mono ?_)) <;> linarith only [h₁,h₂,h₃]

theorem shell_radius (h : ((z,n),y) ∈ F.shells N) :
    |log (clearance (F.husk N (z,n)) y)| ≤
      (log 2 + inward F N) + rootHeight F z + n * log F.ratio.val := by
  have he : F.pit N z.2.1 ≤ z.2.1.2.val :=
    mul_le_of_le_one_left z.2.1.2.property.le
      (inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le))
  have hv : radius (y-z.2.1.1) ≤ z.2.1.2.val :=
    h.2.le.trans ((mul_le_of_le_one_right (show 0 ≤ F.pit N z.2.1 from
      (resize (F.finer (N.core+N.hollow)) z.2.1).2.property.le)
        (inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge))).trans he)
  have hc : 0 ≤ inward F N := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h' : rootHeight F z ≤ inward F N + rootHeight F z + n * log F.ratio.val :=
    (le_add_of_nonneg_left hc).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge)))
  have hq := (fits_pad F z.1 z.2.1).mono h'
  exact ((box_husk F N z n).distance hq.nonneg (hv.trans hq.bounds.2)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Convert logarithmic phase bounds into cost estimates at
precisely the points used by the scalar density integral. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (Rooted Hulled Tuning pad clearance resize)
open Network.Flow.Frame (wrap shellsOnly)

variable {N : Tuning κ} {p : Hulled} {q : Sphere} {y : Point 2} {n a : ℕ} {R : ℝ}

variable {δ : ℝ} {r : ℕ}
open Flow.Frame (Place)
open Real

def tax (δ : ℝ) (b : P → ℝ) (p : P × Fin r) := exp (δ * b p.1)

def levy (δ : ℝ) (b : P → ℝ) (p : (P × ℕ) × Fin r) :=
  exp (δ * b p.1.1) * (3/2:ℝ)^p.1.2

theorem measurable_tax {b : P → ℝ} (h : Measurable b) :
    Measurable (tax (r := r) δ b) :=
  Real.measurable_exp.comp (measurable_const.mul (h.comp measurable_fst))

theorem measurable_levy {b : P → ℝ} (h : Measurable b) :
    Measurable (levy (r := r) δ b) :=
  (Real.measurable_exp.comp (measurable_const.mul (h.comp (measurable_fst.comp measurable_fst)))).mul
    ((measurable_from_nat (f := fun n : ℕ => (3/2:ℝ)^n)).comp (measurable_snd.comp measurable_fst))

theorem measurable_phase_cost (F : Frame κ) (r : ℕ) (τ : ℝ) :
    Measurable (cost τ (phase (r := r) F)) :=
  (measurable_of_countable (fun n : ℤ => (τ ^ n.natAbs)⁻¹)).comp (measurable_phase F r)

omit [MeasurableSpace P] in
theorem Margin.spot_cost (h : Margin F δ) (m : ℕ) (σ : P → Family) (p : P × Fin r)
    {C : ℝ} (hy : |log (clearance (σ p.1) y)| ≤ C + R + n * log F.ratio.val) :
    |cost (discount F δ) (phase F) (F.spot m σ (p,y))| ≤
      exp (δ * (C + (m+1) * log F.period)) * (exp (δ * R) * (3/2)^n) := by
  have he : phase F (F.spot m σ (p,y)) =
      F.octave (clearance (σ p.1) y) - (m:ℤ) := by
    change F.octave (F.period ^ (F.octave (clearance (σ p.1) y) - (m:ℤ))) = _
    rw [Frame.octave,← Real.rpow_intCast,Real.logb_rpow F.period_pos F.period_gt.ne',
      Int.floor_intCast]
  unfold cost
  rw [he,abs_of_pos (inv_pos.mpr (pow_pos h.unit.1 _))]
  exact h.at_shell m n hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A single measurable decomposition of every shell followed by
the actual summation over the shell index. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (Rooted Hulled Tuning pad clearance resize)
open Network.Flow.Frame (wrap shellsOnly)

variable {N : Tuning κ} {p : Hulled} {q : Sphere} {y : Point 2} {n a : ℕ} {R : ℝ}

open Network.Flow (Motor Weight)
open Frame (Place)
variable {δ : ℝ} {r : ℕ} {E : F.Quantity o (Place r)}
    {b : Q → ℝ} {σ : Q × ℕ → Family} {U : Set ((Q × ℕ) × Point 2)}

def Margin.by_shell (h : Margin F δ) (h₀ : Placed (discount F δ) E)
    (hE : E.weight = F.placed r) (m : ℕ) (hσ : Measurable σ) (hU : MeasurableSet U)
    (c : Weight (Q × ℕ)) (hb : Measurable b) (C : ℝ)
    (hC : ∀ p y, (p,y) ∈ U →
      |log (clearance (σ p) y)| ≤ C + b p.1 + p.2 * log F.ratio.val) :
    Timed F (discount F δ) (levy δ b)
      (F.denseAt E hE m σ hσ U hU (fun _ => 1) measurable_const (fun _ => one_pos) c) := by
  refine h₀.denseAt h.unit hE m hσ hU (fun _ => 1) measurable_const (fun _ => one_pos) c
    (measurable_phase_cost _ _ _) (measurable_levy hb) (fun _ => ?_)
    (Real.exp_pos (δ * (C + (m+1) * log F.period))).le (fun p y hy => ?_)
  · unfold levy
    positivity
  exact h.spot_cost m σ p (hC p.1 y hy)

def Margin.from_shells (h : Margin F δ) {Y : F.Quantity o ((Q × ℕ) × Fin r)}
    (hy : Timed F (discount F δ) (levy δ b) Y)
    (c : Weight (Q × Fin r)) (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) :
    Timed F (discount F δ) (tax δ b)
      (F.tally (Y.pull (fun p : (Q × Fin r) × ℕ => ((p.1.1,p.2),p.1.2))
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))) c G hG) :=
  Timed.tally (b := tax δ b)
    (hy.pull (fun p : (Q × Fin r) × ℕ => ((p.1.1,p.2),p.1.2))
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))) h.unit c G hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The phase decomposition on all three integration regions
uses the original scale, kernel, and summation for each region. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (Rooted Hulled Tuning pad clearance resize)
open Network.Flow.Frame (wrap shellsOnly)

variable {N : Tuning κ} {p : Hulled} {q : Sphere} {y : Point 2} {n a : ℕ} {R : ℝ}

open Network.Flow (Motor Weight)
open Frame (Place)
variable {δ : ℝ} {r : ℕ} {E : F.Quantity o (Place r)}
    {b : Q → ℝ} {σ : Q × ℕ → Family} {U : Set ((Q × ℕ) × Point 2)}

def Margin.halo (h : Margin F δ) (N : Tuning κ) (h₀ : Placed (discount F δ) E)
    (hE : E.weight = F.placed r) (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) :
    Timed F (discount F δ) (tax δ (rootHeight F)) (F.halo N E hE G hG) :=
  h.from_shells (h.by_shell h₀ hE N.fine (F.measurable_husk N) (F.measurableSet_shells N)
    (F.diagram.pull _ (F.measurable_husk N)) (measurable_rootHeight F) (log 2 + inward F N)
    (fun _ _ hy => shell_radius hy)) (F.rest r) G hG

def Margin.exterior (h : Margin F δ) (N : Tuning κ) (h₀ : Placed (discount F δ) E)
    (hE : E.weight = F.placed r) (G : F.Quantity o ℕ) (hG : G.weight = Weight.one)
    (hσ : Measurable σ) {q₀ : Q → Sphere} (hq : Measurable q₀) (a : ℕ)
    (c : Weight Q) (hb : Measurable b)
    (hC : ∀ p y, (p,y) ∈ F.beyond N q₀ a →
      |log (clearance (σ p) y)| ≤ reachCost F N a + b p.1 + p.2 * log F.ratio.val) :
    Timed F (discount F δ) (tax δ b) (F.exterior N E hE G hG σ hσ q₀ hq a c) :=
  h.from_shells (h.by_shell h₀ hE N.fine hσ (F.measurableSet_beyond N hq a)
    (F.diagram.pull (fun p => pad (σ p) (q₀ p.1))
      (Flow.measurable_pad.comp (hσ.prodMk (hq.comp measurable_fst))))
    hb (reachCost F N a) hC) (c.pull Prod.fst measurable_fst) G hG

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {M : Motor F N r o}

def Margin.bulk (h : Margin F δ) (h₀ : Placed (discount F δ) M.density) :
    Timed F (discount F δ) (tax δ (extent F)) M.bulk := by
  refine h₀.denseAt h.unit M.density_weight N.fine measurable_fst (F.measurableSet_bulkSet N)
    (fun p => Flow.expense F.ratio.val p.1.2)
    ((Flow.measurable_size _).comp measurable_fst) (fun p => Flow.size_pos _ p.1)
    (F.diagram.pull Prod.fst measurable_fst) (measurable_phase_cost _ _ _)
    (measurable_tax (measurable_extent F)) (fun _ => Real.exp_pos _)
    (Real.exp_pos (δ * (reachCost F N 0 + (N.fine+1) * log F.period))).le ?_
  intro p y hy
  have hc := h.spot_cost N.fine Prod.fst p (bulk_radius hy)
  rw [pow_zero,mul_one] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
