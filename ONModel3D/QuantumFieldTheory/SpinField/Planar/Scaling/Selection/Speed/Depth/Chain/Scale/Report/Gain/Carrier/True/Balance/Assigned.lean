module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Switch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector

/-! The conditional lexicographic source of the record alphabet
is exactly the source of the specified route, up to the private coin cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open UniqueCFT.Report (Law)
open Meet.Reading (Hilbert)
open Schedule (lex)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Tier (Slim Glides fixed)
open Real (exp)

variable {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype U] {m k N : ℕ} {K : Channel (width m) A} {κ δ d D e E : ℝ}
    {hc : Meet.Mixing.Interior K} {B : ℕ → ℝ} {r : Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}

abbrev Update.block (s : Update ν hc κ δ B) := blockTable s.p s.base.entries_pos m

def Assigned (s : Update ν hc κ δ B) (r : Route A (Word A m)) (k : ℕ) (d D : ℝ) : Prop :=
  ∃ X Y : Hilbert s.p',
    summed s.p' (Tier.fixed ν s.p' s.O) - advance s.hh s.base.entries_pos s.push
      (summed s.p (Tier.fixed ν s.p s.P)) = X + Y ∧
    Slim s.top.entries_pos k d D X ∧ Glides s.hh' s.top.entries_pos k d D Y ∧
    ∀ N : ℕ, 16 ≤ N → ∃ a : ℝ, NormLE s.p' k (D*exp (-(d*N)))
      (X - (acted s.block r s.top.entries_pos lex N + a • (Hilbert.tests s.p').one))

omit [Nonempty A] in
theorem expand_offset (q : Letters A) (g : Word A N → ℝ) (a : ℝ) :
    (Hilbert.tests q).expand (box N) (fun y => g y + a) =
      (Hilbert.tests q).expand (box N) g + a • (Hilbert.tests q).one := by
  rw [← Feedback.expand_one q (box N),← Meet.Correction.expand_apply,← Meet.Correction.expand_apply,
    ← Meet.Correction.expand_apply,← map_smul,← map_add]
  exact congrArg _ (funext fun y => by simp)

variable [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]

theorem Track.expense (t : Track A r J b G) (s : Update ν hc κ δ B)
    (hr : r.kernel = Meet.Terminal.rule hc 0) (f : Payment (Word A m × U)) (a : ℝ)
    (hf : ∀ (V : Finset Site) (v : Site), v ∈ V → ∀ x,
      f V v x = changeAt G lex (field ν (grouped s.P m) V) v x + a) (N : ℕ) :
    Balance.expense ν s.p' (Hidden s.P m J) s.O (b ∘ Prod.snd) f N =
      acted s.block r s.top.entries_pos lex N + a • (Hilbert.tests s.p').one := by
  have hs := reads_last t.channel (grouped s.P m)
  rw [hr,← s.coarsen] at hs
  have h₀ : (0:Site) ∈ box N := Critical.mem_box_norm.mpr (by simp)
  let P := field ν (grouped s.P m) (box N)
  let Q := field ν s.O (box N)
  have he : delivered ν (Hidden s.P m J) s.O (b ∘ Prod.snd) (box N) (f (box N) 0) =
      fun y => routeSource lex 0 Q r P y + a := by
    funext y
    rw [delivered,funext (hf _ _ h₀)]
    have hi := hs.image ν (box N)
    rw [field_tape] at hi
    rw [Hidden,field_tape,hi.post_add]
    refine congrArg₂ (· + ·) (t.conditioned lex 0 P Q y) ?_
    obtain ⟨x,rfl⟩ := hi.surj y
    rw [← hi.expect,expect_const]
  rw [Balance.expense,he,expand_offset,acted,Update.block,block_field s.base,table_field s.top]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
