module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convert the actual strong magnetic sheet to the terminal fee.
The first mark of every packet retains one factor of the gain in
the per-occurrence constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal Pocket
open Real (exp)
open Speed.Depth.Radial.Magnetic.Word
variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {t : Grade.Gain F o} {η : Wide} {A C Δ K M : ℝ}
    {w : Atlas.Space}

local notation "χ" => AddMonoidHom.id ℝ
local notation "B" => F.ratio.val
local notation "S" => Grade.Sample t b η C A Δ

def base (t : Grade.Gain F o) (η : Wide) := max 1 (F.cost * t.a * exp η.val)
def mark (t : Grade.Gain F o) (η : Wide) := markPrice B / t.a * exp η.val
def slope (F : Frame κ) (η : Wide) := η.val * gapRate F.ratio.val
def height (C : ℝ) (η : Wide) := C * exp η.val

omit [Fintype κ] in
theorem mark_pos (t : Grade.Gain F o) (η : Wide) : 0 < mark t η :=
  mul_pos (div_pos (markPrice_pos F.ratio.property) (zero_lt_one.trans_le t.one)) (Real.exp_pos _)

omit [Fintype κ] in
theorem scalar_le {v : Family} (hc : 0 ≤ C) (t : Grade.Gain F o) (η : Wide) :
    C*load B F.cost η.val v / t.a^Grade.total v ≤
      fee (base t η) (mark t η) v * (height C η*exp (slope F η*gaps v.2 (breadth B v.2))) := by
  have ht := zero_lt_one.trans_le t.one
  have he := pow_le_pow_right₀ t.one (Grade.count_le v)
  rw [pow_add] at he
  have h₁ : C*load B F.cost η.val v / t.a^Grade.total v ≤
      C*load B F.cost η.val v * t.a^v.1 / t.a^count v.2 := by
    rw [div_le_div_iff₀ (pow_pos ht _) (pow_pos ht _),mul_assoc (C*_) (t.a^v.1),mul_comm (t.a^v.1)]
    exact mul_le_mul_of_nonneg_left he
      (mul_nonneg hc (load_pos F.ratio.property F.cost_pos _ _).le)

  refine h₁.trans ?_
  unfold fee base height mark slope
  have hC := mul_pos (mul_pos F.cost_pos ht) (Real.exp_pos η.val)
  have hm := mark_pos t η
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le (le_max_right (1:ℝ) _) v.1)
      (pow_pos hm _).le) (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) (Real.exp_pos _).le))
  unfold load expense
  simp only [Fintype.card_fin,mul_pow,div_pow,← Real.exp_natCast_mul]
  let Y := gaps v.2 (breadth B v.2)
  have h₀ : exp (η.val*(1+v.1+count v.2+gapRate B * Y)) =
      exp η.val * exp (v.1*η.val) * exp (count v.2*η.val) * exp (η.val*gapRate B*Y) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [h₀]
  apply le_of_eq
  field_simp
  ring

theorem estimate (p : S) :
    Mixed.Terminal.Estimate b p.L p.D F χ (base t η) (mark t η) (height C η) (slope F η) (fun _ => True) := by
  intro v hv ht _
  have hu := zero_lt_one.trans_le t.one
  change ‖p.L (b.state p.L p.D F v)‖ ≤ _
  rw [Real.norm_eq_abs,← b.state_eq p.L p.D p.printed hv ht]
  have hC := (zero_le_one.trans (le_max_left _ _)).trans p.paid
  refine le_trans ?_ (scalar_le (v := v) hC t η)
  rw [le_div_iff₀ (pow_pos hu _),mul_comm]
  exact (t.value_bound η p.x v).trans (mul_le_mul_of_nonneg_right p.paid
    (load_pos F.ratio.property F.cost_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end

/-! One exponent interval controls all contractions of a real
magnetic sample, including those after changing the chart. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal Pocket
open Real (exp)
open Speed.Depth.Radial.Magnetic.Word
variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {t : Grade.Gain F o} {η : Wide} {A C Δ K M : ℝ}
    {w : Atlas.Space}

local notation "χ" => AddMonoidHom.id ℝ
local notation "B" => F.ratio.val
local notation "S" => Grade.Sample t b η C A Δ

def bound (F : Frame κ) (Δ : ℝ) := (16*F.period)^max 0 (Δ+1)

omit [Fintype κ] in
theorem bound_one (F : Frame κ) (Δ : ℝ) : 1 ≤ bound F Δ :=
  Real.one_le_rpow (by linarith only [F.period_gt]) (le_max_left _ _)

theorem charge_le (p : S) {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 16) (x : Leg) :
    ‖magnify p.δ (snap F r) x‖ ≤ bound F Δ := by
  let a := x.2.1.val/(snap F r x).val
  have hp := (snap F r x).property
  obtain ⟨h₁,h₂⟩ := snap_range F (zero_lt_one.trans_le hr) x
  have ha : 1 ≤ a := hr.trans ((le_div_iff₀ hp).mpr h₁)
  have hb : a ≤ 16*F.period :=
    ((div_le_iff₀ hp).mpr h₂).trans (mul_le_mul_of_nonneg_right hr' F.period_pos.le)
  change ‖a^p.δ‖ ≤ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ha) _)]
  exact (Real.rpow_le_rpow_of_exponent_le ha (p.close.2.trans (le_max_right _ _))).trans
    (Real.rpow_le_rpow (zero_le_one.trans ha) hb (le_max_left _ _))

omit [Fintype κ] in
theorem rate (t : Grade.Gain F o) (η : Wide) : Rate χ (base t η) (mark t η) :=
  ⟨fun x y => (norm_mul_le x y),norm_one.le,le_max_left ..,mark_pos t η⟩

local notation "H₀" => bound F Δ
local notation "C₀" => base t η

theorem cost (p : S) (hf : Fit F) (he : F.ends = b.ends) (hw : ‖w‖ = 1)
    (ht : Width F b.unit K) (hk : F.period ≤ K)
    (hm : Desk b p.D χ ((H₀)*(C₀)) M) :
    Cost b p.L p.D F χ w K (C₀) (H₀) M (mark t η) (height C η) (slope F η) := by
  have hc : 0 ≤ C := (zero_le_one.trans (le_max_left _ _)).trans p.paid
  refine ⟨hf,he,rate ..,hw,ht,hk,bound_one ..,hm,
    mul_nonneg hc (Real.exp_pos _).le,mul_nonneg η.nonneg (gapRate_pos _).le,
    fun z _ => ⟨_,induced_changes p.K p.δ _ z w,charge_le p le_rfl (by norm_num)⟩,
    fun z _ => ⟨_,induced_changes p.K p.δ _ z w,charge_le p (by norm_num) le_rfl⟩,
    estimate p,?_⟩
  exact fun z hz => (agree p.data.conformal hz hw).estimate b p.D hf (estimate p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end

/-! Fix all constants before taking labels or varying the real
sample. Only the entry bound on the inverse matrix is needed. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal Pocket
open Real (exp)
open Speed.Depth.Radial.Magnetic.Word
variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {t : Grade.Gain F o} {η : Wide} {A C Δ K M : ℝ}
    {w : Atlas.Space}

local notation "χ" => AddMonoidHom.id ℝ
local notation "B" => F.ratio.val
local notation "S" => Grade.Sample t b η C A Δ

def width (F : Frame κ) (b : Book κ) := max F.period (64*F.period/b.unit.val)

theorem uniform (t : Grade.Gain F o) (b : Book κ) (η : Wide)
    (C A Δ : ℝ) (hf : Fit F) (he : F.ends = b.ends) :
    ∃ M > (0:ℝ), ∀ p : Grade.Sample t b η C A Δ, ∀ w : Atlas.Space, ‖w‖ = 1 →
      Cost b p.L p.D F χ w (width F b) (base t η) (bound F Δ) M (mark t η) (height C η) (slope F η) := by
  let K := width F b
  obtain ⟨M,hM⟩ := desk b (0 : Module.End ℝ (κ → ℝ)) χ (bound F Δ*base t η)
  have ht : Width F b.unit K := (div_le_iff₀ b.unit.property).mp (le_max_right _ _)
  refine ⟨max M A,hM.pos.trans_le (le_max_left _ _),?_⟩
  intro p w hw
  refine cost p hf he hw ht (le_max_left _ _) ?_
  have hm : M ≤ max M A := le_max_left _ _
  refine ⟨hM.large.trans hm,hM.rows.trans hm,?_,fun i => (hM.left i).trans hm,
    fun i => (hM.right i).trans hm,fun i j => (hM.front i j).trans hm,
    fun i j => (hM.rear i j).trans hm⟩
  intro i j
  change ‖Book.entry p.D i j‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (p.bound i j).trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
