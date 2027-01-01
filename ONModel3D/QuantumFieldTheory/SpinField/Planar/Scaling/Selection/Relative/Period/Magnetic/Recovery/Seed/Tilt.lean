module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Weight

/-! The mark compensation cancels in every ordinary exterior reading after tilting the column on the higher priced frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration
open Network.Flow.Slot (Room arm armLabel point)
open scoped Ring

variable [Fintype κ] {G : Network.Flow.Frame κ} {γ τ : ℝ}
    {η : Wide} (h : Room F q η γ) (h' : Room G v η γ)
    (p : Flow.Slot.Placement F q) (p' : Flow.Slot.Placement G v)
    (hτ : 1 ≤ τ)


open Network.Flow.Slot (pairing pairing_point)
variable {o : F.Tables} {o' : G.Tables}
    {x : Table.Map F.Tone} {x' : Table.Map G.Tone}

def Matches (τ : ℝ) (η : Wide) (o : F.Tables) (o' : G.Tables)
    (x : Table.Map F.Tone) (x' : Table.Map G.Tone) : Prop :=
  value G.cost G.period_pos (G.put o' η.width x') η.width =
    High.weight τ (value F.cost F.period_pos (F.put o η.width x) η.width)

omit [Fintype κ] in
theorem matches_point (hx : Matches τ η o o' x x') {O : Family} (ho : Plain O)
    (w : Flow.Slot.Local G v) :
    pairing h'.fit.one h'.upper η O o' x' (High.tilt hτ (point η w)) =
      value F.cost F.period_pos (F.put o η.width x) η.width (join O w.val) := by
  have h₀ := zero_lt_one.trans_le hτ
  have hn : count O.2 = 0 := Finset.sum_eq_zero fun i _ => ho i
  rw [High.tilt_point,High.atom,map_smul,smul_eq_mul,pairing_point,congrFun hx,High.weight,
    count_join,hn,zero_add,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ h₀.ne')]

variable {r : ℕ} (D : (Fin r → ℝ) →L[ℝ] κ → ℝ)
    (Z : Flow.Seq ((Fin r → ℝ) →L[ℝ] Fin r → ℝ)) (y : Fin r → ℝ)

theorem matches_ladder (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.ends = F.ends) (hx : Matches τ η o o' x x')
    {O : Family} (ho : Plain O) :
    pairing h'.fit.one h'.upper η O o' x' (High.tilt hτ (ladder h' p' D Z y)) =
      pairing h.fit.one h.upper η O o x (ladder h p D Z y) :=
  compare_ladder h h' p p' D Z y hp hl he (pairing h.fit.one h.upper η O o x)
    ((pairing h'.fit.one h'.upper η O o' x').comp (High.tilt hτ))
    (fun w => value F.cost F.period_pos (F.put o η.width x) η.width (join O w))
    (pairing_point h.fit.one h.upper η O o x) (matches_point h' hτ hx ho)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
