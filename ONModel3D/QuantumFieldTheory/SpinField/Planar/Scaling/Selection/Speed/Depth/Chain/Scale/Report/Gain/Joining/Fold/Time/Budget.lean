module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Tally
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Insertion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

/-! Allow the cost of a marked sphere to grow by a factor of
three halves at each shell. The half-weight in the shell sum
then leaves a summable factor of three quarters. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

def stretch (b : P → ℝ) (p : P × ℕ) := b p.1 * (3/2:ℝ)^p.2

def shell_price (b : P → ℝ) :
    Priced Measure.count (fun p => (1/2:ℝ)^p.2) (stretch b) b := by
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  refine ⟨fun p => (3/4:ℝ)^p.2,
    (measurable_from_nat (f := fun n : ℕ => (3/4:ℝ)^n)).comp measurable_snd,
    4,by norm_num,fun _ => integrable_count_iff.mpr hs.summable.norm,
    fun _ => ?_,fun p => .of_forall fun n => ?_⟩
  · have he (n : ℕ) : |(3/4:ℝ)^n| = (3/4:ℝ)^n := abs_of_nonneg (by positivity)
    simp only [he]
    rw [Flow.count_series hs]
    norm_num
  · change b p * (3/4:ℝ)^n = (1/2:ℝ)^n * (b p * (3/2:ℝ)^n)
    rw [mul_left_comm _ (b p),← mul_pow]
    norm_num

def Timed.tally {b : P → ℝ} {S : F.Quantity o (P × ℕ)}
    (h : Timed F τ (stretch b) S) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (c : Flow.Weight P) (G : F.Quantity o ℕ) (hG : G.weight = Flow.Weight.one) :
    Timed F τ b (F.tally S c G hG) :=
  ((h.scale (c.pull Prod.fst measurable_fst) (fun p => F.puff p.2) F.measurable_puff).weigh
    (G.pull Prod.snd measurable_snd) (Symbol.pull_one hG _ _)).integral hτ rfl
      ((measurable_from_nat (f := fun j : ℕ => ((1/2:ℝ))^j)).comp measurable_snd)
        zero_le_two (fun _ => Frame.half_integrable) (fun _ => Frame.half_integral) (shell_price b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Reuse the actual integration region and the source price test.
A bound on the phase cost is needed only inside that region. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open QFTInfra.Foundation (Point)
open Network.Flow (Family)
open Frame (Place)

variable {r : ℕ} {E : F.Quantity o (Place r)}
    {a : Place r → ℝ} {b : Q × Fin r → ℝ} {σ : Q → Family} {U : Set (Q × Point 2)}

def Timed.denseAt (h : Timed F τ a E) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hE : E.weight = F.placed r) (m : ℕ) (hσ : Measurable σ) (hU : MeasurableSet U)
    (A : Q → ℝ) (hA : Measurable A) (hA' : ∀ q, 0 < A q) (c : Flow.Weight Q)
    (ha : Measurable a) (hb : Measurable b) (hp : ∀ p, 0 < b p) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ p y, (p.1,y) ∈ U → |a (F.spot m σ (p,y))| ≤ C * b p) :
    Timed F τ b (F.denseAt E hE m σ hσ U hU A hA hA' c) := by
  have hs := (h.pull (F.spot m σ) (F.measurable_place m hσ)).scale
    ((c.pull Prod.fst measurable_fst).pull Prod.fst measurable_fst) (fun _ => 1) measurable_const
  have hg := F.measurable_grain (r := r) m hσ hU
  refine hs.average hτ rfl hg (hA.comp measurable_fst) (fun p => hA' p.1) F.bound_nonneg ?_
  refine price_of_bound (Flow.measurable_fairKernel hg (hA.comp measurable_fst))
    (ha.comp (F.measurable_place m hσ)) hb hp F.bound_nonneg
    (Flow.fairKernel_integrable hg) (Flow.fairKernel_bound hg F.bound_nonneg (fun p => hA' p.1))
    hC fun p y hn => hc p y ?_
  by_contra hno
  apply hn
  simp [Flow.fairKernel,Frame.grain,hno]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A sufficiently small positive exponent absorbs one long
period in the shell series and in the centered arm at the same
time. The exponent can be decreased before selecting the lift. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Real

def discount (F : Frame κ) (δ : ℝ) := exp (-(δ * log F.period))

structure Margin (F : Frame κ) (δ : ℝ) : Prop where
  pos : 0 < δ
  shell : δ * log F.ratio.val ≤ log (3/2)

variable {δ : ℝ}

theorem margin (F : Frame κ) : ∀ᶠ δ : ℝ in 𝓝[>] 0, Margin F δ := by
  have hd : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun δ : ℝ => δ * log F.ratio.val) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hd.mul_const (log F.ratio.val)
  filter_upwards [self_mem_nhdsWithin,ht.eventually
    (ge_mem_nhds (log_pos (by norm_num : (1:ℝ) < 3/2)))] with δ h h'
  exact ⟨h,h'⟩

theorem Margin.unit (h : Margin F δ) : discount F δ ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos h.pos (log_pos F.period_gt)))⟩

theorem Margin.arm (h : Margin F δ) : (1/2:ℝ) ≤ discount F δ ^ F.long := by
  have he : log F.ratio.val = F.long * log F.period := log_pow _ _
  have hp := h.shell
  rw [he] at hp
  rw [discount,← exp_natCast_mul]
  have hl : -(log (3/2)) ≤ (F.long:ℝ) * -(δ * log F.period) := by linarith only [hp]
  refine le_trans ?_ (exp_le_exp.mpr hl)
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 3/2)]
  norm_num

theorem phase_cost (F : Frame κ) (δ : ℝ) (p : ℤ) :
    (discount F δ ^ p.natAbs)⁻¹ = exp (δ * (|(p:ℝ)| * log F.period)) := by
  rw [discount,← exp_natCast_mul,← exp_neg,Nat.cast_natAbs,Int.cast_abs]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Charge the new sphere through the logarithm of the clearance.
The integer floor and the fixed displacement consume only a
constant. At shell n the cost grows by at most (3/2)^n. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Real

theorem octave_cost (F : Frame κ) (m : ℕ) (x : ℝ) :
    |((F.octave x - (m:ℤ) : ℤ) : ℝ)| * log F.period ≤ |log x| + (m+1) * log F.period := by
  have hl := log_pos F.period_gt
  have h₁ : (F.octave x:ℝ) * log F.period ≤ log x :=
    (le_div_iff₀ hl).mp (Int.floor_le (logb F.period x))
  have h₂ : log x < ((F.octave x:ℝ)+1) * log F.period :=
    (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (logb F.period x))
  rw [Int.cast_sub,Int.cast_natCast]
  have he (y : ℝ) : |y| * log F.period = |y * log F.period| := by
    rw [abs_mul,abs_of_pos hl]
  rw [he,abs_le]
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hl.le
  constructor <;> linarith only [h₁,h₂,hl,hn,le_abs_self (log x),neg_le_abs (log x)]

variable {δ : ℝ}

theorem Margin.at_shell (h : Margin F δ) (m n : ℕ) {x C R : ℝ}
    (hx : |log x| ≤ C + R + n * log F.ratio.val) :
    (discount F δ ^ (F.octave x - (m:ℤ)).natAbs)⁻¹ ≤
      exp (δ * (C + (m+1)*log F.period)) * (exp (δ * R) * (3/2)^n) := by
  have hv := (octave_cost F m x).trans (add_le_add hx le_rfl)
  have h₀ : (3/2:ℝ)^n = exp (n * log (3/2)) := by
    rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 3/2)]
  rw [phase_cost,h₀,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hv h.pos.le,
    mul_le_mul_of_nonneg_left h.shell (Nat.cast_nonneg n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
