module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sample

/-! Read bounded and marked rows directly from separated continuous kernels before reconstruction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (Exchangeable)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

open Mark (Book gram panel moment)
open Slot (Room Placement ValidLocal)
open Mark.Book (Remote)

variable [Fintype κ] {o : F.Tables} {t : Gain F o} {b : Book κ}
    {η : Wide} {u γ C A Δ : ℝ} {w O : Family}

structure Raw (t : Gain F o) (b : Book κ) (η : Wide) (C A Δ : ℝ) where
  K : Kernel 2
  δ : ℝ
  exchangeable : Exchangeable K
  conformal : Critical.Interaction.Conformal K δ
  continuous : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x}
  close : δ ∈ Set.Icc (Δ-1) (Δ+1)
  D : Module.End ℝ (κ → ℝ)
  right : ∀ y, gram F (law K δ) (D y) = y
  bound : ∀ i j, |Book.entry D i j| ≤ A
  x : Table.Map F.Tone
  printed : b.Printed (law K δ) D F (t.actual η x)
  paid : max 1 ‖F.put t.sheet η.width x‖ ≤ C

namespace Raw

open Mark
open Letter.Period.Magnetic.Short (lens_val)
open Letter.Period.Magnetic.Print (similar_move)
open Slot (shrinkBy)

theorem law_dilates (hx : Exchangeable K) (hc : Critical.Interaction.Conformal K δ)
    (B : Spacing) :
    Dilates (moment (law K δ)) B (B.val^(-δ)) := by
  constructor
  · intro n v _
    rw [moment,moment,← move_word,similar_move (Raw.law_similar hx hc)]
  intro n v hv i
  have he : shrinkBy (lens B n) (leaf (Frame.unit,i)) = leaf ((0,lens B n),i) := by
    refine Sigma.ext rfl (heq_of_eq (funext fun _ => ?_))
    refine congrArg Sum.inl (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl))
    · exact smul_zero _
    exact mul_one _
  rw [he,leg (law_agrees K δ) hv,lens_val,Real.rpow_neg B.property.le,
    ← Real.inv_rpow B.property.le,← Real.rpow_mul_natCast (inv_pos.mpr B.property).le,
    ← Real.rpow_natCast_mul (inv_pos.mpr B.property).le,mul_comm (n:ℝ)]

local notation "S" => Raw t b η C A Δ

def L (p : S) := law p.K p.δ

def chain (p : S) := panel F p.L p.D p.right

def scalar (O w : Family) (p : S) := view p.L O (word ℝ w)

def reading (O : Family) (p : S) (n : ℕ) := (view p.L O).comp (p.chain.marked n)

theorem unmarked (h : Room F u η γ) (hw : ValidLocal F u w)
    (hp : Plain w) (hO : Remote F O) (hq : Plain O) :
    Limited fun p : S => scalar O w p := by
  let W := join O w
  refine ⟨|C| * load F.ratio.val F.cost η.val W,
    mul_nonneg (abs_nonneg C) (load_pos F.ratio.property F.cost_pos _ _).le,fun p => ?_⟩
  have hl := hO.join h.fit h.upper hw
  have he := b.state_eq p.L p.D p.printed hl (Slot.tuned_join F hO.tuned hw.2.1)
  rw [b.plain p.L p.D h.fit hl (hq.join hp)] at he
  change |scalar O w p| ≤ _
  rw [scalar,Mark.view_word,moment,← he]
  refine (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ t.one (n := total W))).trans ?_
  exact (t.value_bound η p.x W).trans (mul_le_mul_of_nonneg_right
    (p.paid.trans (le_abs_self _)) (load_pos F.ratio.property F.cost_pos _ _).le)

theorem marked (h : Room F u η γ) (he : F.ends = b.ends) (hC : 0 ≤ C)
    (hw : ValidLocal F u w) (hp : Plain w) (hO : Remote F O) (hq : Plain O) :
    Decays t.rate fun (p : S) n => reading O p n (word ℝ w) :=
  ⟨t.cost η C O w,t.cost_nonneg η hC O w,fun p n =>
    t.marked h he p.right (law_dilates p.exchangeable p.conformal F.ratio)
      p.printed p.paid hw hp hO hq n⟩

end Raw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
