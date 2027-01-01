module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Slot
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Average
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

/-! Summing the normalized layers in the Banach space of bounded
measurable functions lets us pass every scalar fiber integral
through the sum by a bounded linear map. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

def pick (P : Type*) [MeasurableSpace P] (u : Wide) (n : ℤ) :
    Slots P →L[ℝ] Table.Map P :=
  Flow.pullback (fun p => (u,n,p)) (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    (fun _ => 1) measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le

theorem pick_apply (T : Slots P) (u : Wide) (n : ℤ) (p : P) :
    pick P u n T p = T (u,n,p) := one_mul _

theorem pick_norm (T : Slots P) (u : Wide) (n : ℤ) :
    ‖pick P u n T‖ ≤ ‖T‖ :=
  (Table.norm_le (norm_nonneg _)).mpr fun p =>
    (congrArg norm (pick_apply T u n p)).trans_le (Table.norm_eval_le T _)

theorem discounted_sum (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (T : Slots P) (u : Wide) :
    Summable fun n : ℤ => τ ^ n.natAbs • pick P u n T := by
  have hg := (summable_geometric_of_lt_one hτ.1.le hτ.2).mul_right ‖T‖
  have hs : Summable fun n : ℤ => τ ^ n.natAbs * ‖T‖ := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using hg
  refine .of_norm_bounded hs fun n => ?_
  rw [norm_smul_of_nonneg (pow_nonneg hτ.1.le _)]
  exact mul_le_mul_of_nonneg_left (pick_norm T u n) (pow_nonneg hτ.1.le _)

theorem Timed.unroll {a : P → ℝ} {S : F.Quantity o P}
    (h : Timed F τ a S) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (T : F.Tables) (u : Wide) :
    ∃ f : Table.Map P, HasSum (fun n : ℤ => τ ^ n.natAbs • pick P u n (h.map T)) f ∧
      ∀ p, a p * f p = S.map T (u,p) := by
  obtain ⟨f,hf⟩ := discounted_sum hτ (h.map T) u
  refine ⟨f,hf,fun p => ?_⟩
  have he := ((Table.eval p).hasSum hf).mul_left (a p)
  have ha : HasSum (fun n : ℤ => τ^n.natAbs * a p * h.map T (u,n,p)) (a p * f p) := by
    refine he.congr_fun fun n => ?_
    rw [map_smul,Table.eval_apply,pick_apply,smul_eq_mul,mul_left_comm,← mul_assoc]
  exact ha.unique (h.sum T u p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A scalar kernel may absorb the input cost and release a new
one when its renormalized absolute integral is uniformly bounded.
This permits the clock of a sphere to depend on the point being
integrated. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {μ : Measure Q} [SFinite μ] {a : P × Q → ℝ} {b : P → ℝ} {g : P × Q → ℝ}

structure Priced (μ : Measure Q) (g a : P × Q → ℝ) (b : P → ℝ) where
  f : P × Q → ℝ
  measurable : Measurable f
  K : ℝ
  nonneg : 0 ≤ K
  integrable : ∀ p, Integrable (fun y => f (p,y)) μ
  bound : ∀ p, ∫ y, |f (p,y)| ∂μ ≤ K
  paid : ∀ p, ∀ᵐ y ∂μ, b p * f (p,y) = g (p,y) * a (p,y)

def Priced.op (h : Priced μ g a b) : Slots (P × Q) →L[ℝ] Slots P :=
  let L := Flow.pullback (fun z : (Wide × (ℤ × P)) × Q => (z.1.1,z.1.2.1,z.1.2.2,z.2))
    ((measurable_fst.comp measurable_fst).prodMk
      (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
        (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))
    (fun _ => 1) measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le
  (Flow.fiber (P := Wide × (ℤ × P)) μ (fun z => h.f (z.1.2.2,z.2))
    (h.measurable.comp (((measurable_snd.comp measurable_snd).comp
      measurable_fst).prodMk measurable_snd)) h.nonneg
    (fun z => h.integrable z.2.2) fun z => h.bound z.2.2).comp L

theorem Priced.op_apply (h : Priced μ g a b) (x : Slots (P × Q)) (u : Wide) (n : ℤ) (p : P) :
    h.op x (u,n,p) = ∫ y, h.f (p,y) * x (u,n,p,y) ∂μ := by
  change (∫ y, h.f (p,y) * (1 * x (u,n,p,y)) ∂μ) = _
  simp only [one_mul]

theorem Priced.exchange {S : F.Quantity o (P × Q)}
    (c : Priced μ g a b) (h : Timed F τ a S) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (T : F.Tables) (u : Wide) (p : P) :
    HasSum (fun n : ℤ => τ^n.natAbs * b p * c.op (h.map T) (u,n,p))
      (∫ y, g (p,y) * S.map T (u,p,y) ∂μ) := by
  let L := Flow.fiber μ c.f c.measurable c.nonneg c.integrable c.bound
  obtain ⟨v,hv,he⟩ := h.unroll hτ T u
  have hu : (∫ y, g (p,y) * S.map T (u,p,y) ∂μ) = b p * L v p := by
    change _ = b p * ∫ y, c.f (p,y) * v (p,y) ∂μ
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [c.paid p] with y hy
    dsimp only at he
    rw [← he,← mul_assoc,← mul_assoc,hy]
  rw [hu]
  refine (((Table.eval p).hasSum (L.hasSum hv)).mul_left (b p)).congr_fun fun n => ?_
  rw [map_smul,map_smul,smul_eq_mul,Table.eval_apply]
  have eq : L (pick (P × Q) u n (h.map T)) p = c.op (h.map T) (u,n,p) := by
    rw [c.op_apply]
    change (∫ y, c.f (p,y) * pick (P × Q) u n (h.map T) (p,y) ∂μ) = _
    simp only [pick_apply]
  rw [eq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Propagate the periods through the two scalar integrations
used by the response. Both use the same admission test as the
original sensor. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {μ : Measure Q} [SFinite μ] {a : P × Q → ℝ} {b : P → ℝ} {g : P × Q → ℝ}
    {S : F.Quantity o (P × Q)} {K : ℝ}

def Timed.integral (h : Timed F τ a S) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    {c : Flow.Weight P} (hc : S.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) (hK : 0 ≤ K)
    (hi : ∀ p, Integrable (fun y => g (p,y)) μ) (hb : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ K)
    (z : Priced μ g a b) :
    Timed F τ b (Symbol.integral μ S c hc g hg hK hi hb) where
  map T := z.op (h.map T)
  analytic := (z.op.analyticAt _).comp h.analytic
  sum T u p := by
    change HasSum _ (∫ y, g (p,y) * (1 * S.map T (u,p,y)) ∂μ)
    simp only [one_mul]
    exact z.exchange h hτ T u p

def Timed.average (h : Timed F τ a S) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    {c : Flow.Weight P} (hc : S.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) {A : P → ℝ} (hA : Measurable A) (hp : ∀ p, 0 < A p)
    (hK : 0 ≤ K) (z : Priced μ (Flow.fairKernel μ g A K) a b) :
    Timed F τ b (Symbol.average μ S c hc hg hA hp hK) :=
  (h.integral hτ hc (Flow.measurable_fairKernel hg hA) hK
    (Flow.fairKernel_integrable hg) (Flow.fairKernel_bound hg hK hp) z).rescale
      (c.grow A hA hp) A hA zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Bounded cost transfer is required only at places charged by
the actual kernel. Nothing is assumed on its zero set. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {μ : Measure Q} [SFinite μ] {a : P × Q → ℝ} {b : P → ℝ} {g : P × Q → ℝ}
    {S : F.Quantity o (P × Q)} {K : ℝ}

variable {C : ℝ}

omit [SFinite μ] in
def price_of_bound (hg : Measurable g) (ha : Measurable a) (hb : Measurable b)
    (hp : ∀ p, 0 < b p) (hK : 0 ≤ K) (hi : ∀ p, Integrable (fun y => g (p,y)) μ)
    (h₁ : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ K)
    (hC : 0 ≤ C) (h : ∀ p y, g (p,y) ≠ 0 → |a (p,y)| ≤ C * b p) :
    Priced μ g a b := by
  let f := fun z : P × Q => g z * (a z / b z.1)
  have hf : Measurable f := hg.mul (ha.div (hb.comp measurable_fst))
  have he (p y) : |f (p,y)| ≤ |g (p,y)| * C := by
    by_cases hz : g (p,y) = 0
    · simp [f,hz]
    rw [show f (p,y) = g (p,y) * (a (p,y) / b p) by rfl,abs_mul,abs_div,abs_of_pos (hp p)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hp p)).mpr (h p y hz)) (abs_nonneg _)
  have hint (p) : Integrable (fun y => f (p,y)) μ :=
    ((hi p).abs.mul_const C).mono' (hf.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun y => (Real.norm_eq_abs _).trans_le (he p y))
  refine ⟨f,hf,K*C,mul_nonneg hK hC,hint,fun p => ?_,fun p => .of_forall fun y => ?_⟩
  · refine (integral_mono (hint p).abs ((hi p).abs.mul_const C) (he p)).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h₁ p) hC
  · change b p * (g (p,y) * (a (p,y) / b p)) = _
    rw [mul_left_comm,mul_div_cancel₀ _ (hp p).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
