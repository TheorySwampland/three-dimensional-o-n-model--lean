module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Spatial.Observed

/-! Carry the spatial column and the measured coefficient on precisely
the same ternary level and in the same channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Report (Step Replacement)
open Letter.Period.Magnetic.Initial
open scoped Classical Topology

namespace Bare.Rooted.Stable.Spatial

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η)
    {β M a n m j i ℓ : ℕ} {H δ C P D σ ε T : ℝ}

local notation "r" => Subtype.val (scale X₀.F ℓ)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Period.Magnetic
open Speed.Depth.Chain.Lookup.Symmetry

variable {c e t b₀ C₀ : ℝ}

open Critical
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (bits)
open Letter.Packet.Field.Radial (System)
open Reference (Reader)
open Gain.Ladder (tri width_tri)

variable {w N₀ : ℕ} {q : ℝ} {ρ : Group3 →* Equiv.Perm A}

variable (Z₀ : A × Tag.Bits → Mass X₀.F u)

def Sensed (M w l : ℕ) (H δ : ℝ) (R : Replacement X₀.F u Δ σ)
    (ρ : Group3 →* Equiv.Perm A) (Y : A × Tag.Bits → Mass X₀.F u)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10) (hσ : 0 < σ)
    (hε : 0 < ε) (t b₀ : ℝ)
    (K : ∀ m, Reference.Channel (width m) (A × Tag.Bits))
    (hi : ∀ m, Meet.Mixing.Interior (K m)) (aux : ℕ → Prop) : Prop :=
  let d₀ := (scale X₀.F l).val
  ∃ (T : ℝ) (hT : 1 ≤ T), ∃ j i, ∃ C ≥ (1:ℝ), ∃ f : ℕ → ℝ, ∀ᶠ a in atTop,
    ∃ z : Lag.Collar X₀.F u d₀ (d₀*δ/10) a, ∃ P D, ∀ᶠ n in atTop,
      let m := level X₀ (tri w) (a+n)
      ∃ g : Cluster.Scheme X₀.F u d₀ H δ m a,
        Euclidean.BlockDepth X₀ z M m n C P D ∧
        Acceleration.rate (B^(a+n)) D d ∈ Set.Ioo (0:ℝ) (((width m:ℝ)^(M+1))⁻¹) ∧
        i < a+n+l ∧ d₀/(width m:ℝ) * B^(a+n+l-i) = (scale X₀.F i).val ∧
        aux m ∧ Observed X₀ Z₀ R Tag.mark (bits ρ) Y hw hθ hσ hε (one_pos.trans_le hT)
          t b₀ g j i n C D (f (a+n)) (K m) (hi m)

theorem sensor_blocks (hp : X₀.F.period = (3:ℝ)^w) (hd : (M:ℝ)+4 < d)
    (sp : Flow.Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d) (k : ℕ)
    (hw : η.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hs : Δ+4*σ < 3/2) (hl : Placement.loss X₀.F θ.val ≤ σ)
    (b : Euclidean.Range u r H δ) (he : 0 < e) (hc : e < c)
    (ht : 0 ≤ t) (htu : t < u) (hb : 1 ≤ b₀) (hC₀ : 0 < C₀)
    {G : Initial.Layout X₀.F u q} {V : ℝ → Reader (A × Tag.Bits)}
    (K : ∀ m, Reference.Channel (width m) (A × Tag.Bits))
    (hi : ∀ m, Meet.Mixing.Interior (K m)) (hE : ∀ m, Expansion (K m) Tag.mark Δ C₀ t)
    (aux : ℕ → Prop)
    (hcomp : ∀ m, aux m → Letter.Packet.Field.Symmetry.Compatible (bits ρ) (K m))
    (haux : ∀ᶠ j in atTop, let m := tri j
      let Γ := Letter.Packet.Sensor.step Δ (K m)
      aux m ∧ Interval.Estimate c e (fun y => Interval.Leg.coefficient sp.system (Γ (V y))) ∧
        ∀ y, |y-c| ≤ e → Interval.Leg.Cell (bits ρ) (Γ (V y))) :
    let R := (X₀.atWidth θ hθ).replacement hg sp k
    R.scalar Tag.mark R.base Z₀ = c → Reading.Sheet θ R G sp.system N₀ → ∀ Z : Reading.Start G θ R c e V,
      Sensed X₀ Z₀ M w ℓ H δ R ρ Z.trial.base hw hθ hg.positive (sub_pos.mpr hc)
        t b₀ K hi aux := by
  intro R hZ₀ L Z
  have hu : u ≤ b₀ := X₀.h.upper.le.trans ((by norm_num : (1/2:ℝ) ≤ 1).trans hb)
  obtain ⟨T,hT,j,i,C,hC,f,hf⟩ := blocks X₀ Z₀ (period_width X₀ hp) hd sp hg k hw hθ hs hl b
    Tag.mark (bits ρ) (by intro g j a; rfl) he hc ht htu hu hC₀ hZ₀ Z.trial
  refine ⟨T,hT,j,i,C,hC,f,?_⟩
  filter_upwards [hf] with a ha
  obtain ⟨z,P,D,hn⟩ := ha
  refine ⟨z,P,D,?_⟩
  have ht' := ternary X₀ hp a (f := fun m =>
    let Γ := Letter.Packet.Sensor.step Δ (K m)
    aux m ∧ Interval.Estimate c e (fun y => Interval.Leg.coefficient sp.system (Γ (V y))) ∧
      ∀ y, |y-c| ≤ e → Interval.Leg.Cell (bits ρ) (Γ (V y))) haux
  filter_upwards [hn,ht'] with n hn h₁
  obtain ⟨g,hd,hr,hi',heq,hz⟩ := hn
  exact ⟨g,hd,hr,hi',heq,h₁.1,Calibrated.observed X₀ Z₀ g L Z hz he hb _ (hi _) (hE _) (hcomp _ h₁.1)
    h₁.2.1 h₁.2.2⟩

end Bare.Rooted.Stable.Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
