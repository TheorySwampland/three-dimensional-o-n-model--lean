module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Shrink

/-! State of a finite local graph on a real marked sheet. Both observation
and propagation use the ordinary printed word with the price of the
exterior marks retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret

open Network Network.Flow Finset
open Network.Flow.Slot (Mass Room Local point pairing armLabel)
open Mark (Space Book gram moment panel)
open Speed.Depth.Radial.Magnetic.Word
open Letter.Period.Magnetic.Initial.Window (reduced)
open Network.Flow.Joint.Change (exterior exterior_apply)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {a γ u : ℝ} {η : Wide}
    {h : Room F u η γ} {o : F.Tables} {x : Table.Map F.Tone}

structure Stamp (h : Room F u η γ) (a : ℝ) (o : F.Tables) (x : Table.Map F.Tone) where
  b : Book κ
  L : Space ℝ →ₗ[ℝ] ℝ
  D : Module.End ℝ (κ → ℝ)
  V : Family → ℝ
  rate : ℝ
  positive : 0 < a
  ends : F.ends = b.ends
  dual : ∀ y, gram F L (D y) = y
  dilation : Mark.Dilates (moment L) F.ratio rate
  printed : b.Printed L D F V
  reads : value F.cost F.period_pos (F.put o η.width x) η.width = weight a V

namespace Stamp

variable (t : Stamp h a o x) (p : Slot.Placement F u)
local notation "E" => Mass F u

def chain := panel F t.L t.D t.dual
def state := t.b.localState t.L t.D F u

theorem arms (n : ℕ) (w : Local F u) :
    t.state (armLabel h.fit h.upper h.lower n w) = t.chain.marked n (t.state w) :=
  Book.arm t.ends t.dual t.dilation h.fit h.upper w.property n

theorem smaller (n : ℕ) (w : Local F u) :
    t.state (reduced h n w) = (t.chain.T^n) (t.state w) := by
  change t.b.state t.L t.D F (Slot.shrinkBy (Slot.scale F n) w.val) = _
  rw [Book.scale_lens,t.b.shrink _ h.fit t.dilation w.property.1]
  rfl

theorem emit (v : κ → ℝ) : Match a η t.state (p.column η v) (t.chain.F v) := by
  change Match _ _ _ _ (Mark.fill (Mark.column F ℝ) v)
  rw [p.column_apply,Mark.fill_apply]
  refine Match.sum _ fun i _ => Match.smul _ ?_
  rw [Mark.column]
  refine Match.sum _ fun j _ => ?_
  let w : Local F u := ⟨_,p.localWord j⟩
  have he : t.state w = Mark.word ℝ (F.lowWord j) :=
    t.b.plain t.L t.D h.fit w.property.1 (F.lowWord_plain j)
  have hu : count w.val.2 = 0 := Finset.sum_eq_zero fun i _ => F.lowWord_plain j i
  rw [← he]
  have hh : Match a η t.state (point η w) (t.state w) := by rw [← atom_unmarked a η w hu]; exact .atom w
  exact .smul _ hh

theorem socket {O : Family} (hO : Book.Remote F O) {U : Space ℝ →ₗ[ℝ] ℝ}
    (hu : t.b.Socket t.L t.D (F := F) O U) (w : Local F u) :
    pairing h.fit.one h.upper η O o x (High.atom a η w) = a^count O.2 * U (t.state w) := by
  have hl := hO.join h.fit h.upper w.property
  have hv := Slot.tuned_join F hO.tuned w.property.2.1
  rw [High.atom,map_smul,smul_eq_mul,Slot.pairing_point,t.reads,weight,
    t.b.state_eq t.L t.D t.printed hl hv,t.b.socket_read t.L t.D h.fit h.upper hO w.property hu,
    count_join,pow_add,inv_pow]
  have hp := t.positive
  change _ = a^count O.2 * U (t.b.state t.L t.D F w.val)
  field_simp

include p in
theorem gather (w : Local F u) :
    exterior F h o x (High.atom a η w) = t.chain.G (t.state w) := by
  funext i
  rw [exterior_apply]
  change _ = Mark.row F t.L i (t.state w)
  rw [Mark.row,LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  have hj := Book.top_remote h.fit p j
  have ht := t.socket hj (t.b.socket_plain t.L t.D h.fit hj (F.topWord_plain j _)) w
  have hn : count (F.topWord j Frame.unit.2).2 = 0 :=
    sum_eq_zero fun k _ => F.topWord_plain j _ k
  rw [ht,hn,pow_zero,one_mul,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  rfl

end Stamp
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret
end
