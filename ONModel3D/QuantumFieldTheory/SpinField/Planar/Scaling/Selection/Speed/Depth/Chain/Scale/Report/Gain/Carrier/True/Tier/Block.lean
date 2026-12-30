module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Block

/-! Grouping a report into blocks keeps the translated rows and a positive
floor. The mixed estimate then gives one common route of positive
channels for every accepted block update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory StatisticalMechanics Reference
open Stress.Fixed.Construction.Mesh.Root.Block (center width)
open Recovery.Layer.Match
open Recovery.Layer.Band.Tree (grouped combine child one)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {L m : ℕ} {P : Sensor A 0 L}

theorem grouped_floor {κ : ℝ} (hκ : 0 < κ) (h : Floor P κ) (m : ℕ) :
    Floor (grouped P m) (κ^(box m).card) := by
  intro σ i w
  have hb : (∏ _ : ↥(box m), κ) ≤ ∏ d, (P.read σ (child m i d)).mass (w d) :=
    prod_le_prod₀ (fun _ _ => hκ.le) fun _ _ => h σ _ _
  rw [prod_const,card_univ,Fintype.card_coe] at hb
  exact hb

theorem grouped_repeated (h : Repeated L P.read) (m : ℕ) :
    Repeated (combine m L) (grouped P m).read := by
  intro σ i
  refine congrArg (fun f : ↥(box m) → Law A => Law.array f) (funext fun d => ?_)
  change P.read σ (child m i d) = P.read (StatisticalMechanics.shift (center 0 (combine m L) i) σ) (child m 0 d)
  rw [h σ (child m i d),h (StatisticalMechanics.shift _ σ) (child m 0 d),Stiffness.Stem.shift_shift,
    Draw.center_child,Draw.center_child]
  simp only [center,smul_zero,zero_add]

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Type} [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {K : Channel (width m) A} {η : ℝ}

/-- The positive route and its floor threshold are chosen before the sensor. -/
theorem selected_route (hc : Meet.Mixing.Interior K) (t : Trail Z) (H : Word A m → Law Z) (hη : 0 < η) :
    ∃ r : Route A (Word A m), r.kernel = Meet.Terminal.rule hc 0 ∧ ∃ a > (0:ℝ),
    ∀ {L : ℕ} {ν : ProbabilityMeasure Ω} {p q : Letters A} {P : Sensor A 0 L}
      {O : Sensor A 0 (combine m L)} {κ κ₀ ε : ℝ},
      κ ≤ a → κ ≤ κ₀^(box m).card → Reported ν q P κ₀ ε → Reported ν p O κ η →
      O = (one P m (Meet.Terminal.rule hc)).output →
      t.Start (grouped P m) (Meet.Terminal.rule hc 0) H (η/2) →
        r.Valid (grouped P m) η ∧ Flight ν p O κ η r.length (grouped P m) (rule hc) := by
  obtain ⟨r,he,hv⟩ := t.route (Meet.Terminal.rule hc 0) H hη
  obtain ⟨a,ha,hf⟩ := r.flight
  refine ⟨r,he,a,ha,?_⟩
  intro L ν p q P O κ κ₀ ε hκ hκ₀ h h' ho hx
  have hg : Floor (grouped P m) κ := fun σ i w => hκ₀.trans (grouped_floor h.positive h.floor m σ i w)
  have hvalid := hv _ hx
  refine ⟨hvalid,?_⟩
  have hroute := hf (ν := ν) (p := p) hκ (grouped_repeated h.repeated m) hg hvalid
  rw [he] at hroute
  subst O
  exact hroute h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
