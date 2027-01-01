module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Decays
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Center

/-! Control all tuned local observations over the same class of bounded printed slices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
  (Hall point labels point_pair Data unit_inv)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

open Mark (Book gram panel moment)
open Slot (Room Placement ValidLocal)
open Mark.Book (Remote)

variable [Fintype κ] {o : F.Tables} {t : Gain F o} {b : Book κ}
    {η : Wide} {u γ C A Δ : ℝ} {w O : Family}

structure Sample (t : Gain F o) (b : Book κ) (η : Wide) (C A Δ : ℝ) where
  Q : FieldLaw 2
  K : Kernel 2
  δ : ℝ
  data : Data Q K δ
  close : δ ∈ Set.Icc (Δ-1) (Δ+1)
  D : Module.End ℝ (κ → ℝ)
  right : ∀ y, gram F (law K δ) (D y) = y
  bound : ∀ i j, |Book.entry D i j| ≤ A
  x : Table.Map F.Tone
  printed : b.Printed (law K δ) D F (t.actual η x)
  paid : max 1 ‖F.put t.sheet η.width x‖ ≤ C

namespace Sample

local notation "S" => Sample t b η C A Δ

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
    t.marked h he p.right (law_dilates p.data.conformal F.ratio)
      p.printed p.paid hw hp hO hq n⟩

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
