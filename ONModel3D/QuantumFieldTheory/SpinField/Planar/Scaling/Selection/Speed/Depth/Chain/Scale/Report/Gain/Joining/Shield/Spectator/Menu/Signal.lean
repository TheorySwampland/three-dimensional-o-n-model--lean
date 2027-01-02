module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Menu.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Orbit
import Mathlib.Tactic.Linarith

/-! Fix the charged signal before passing to the chosen physical ray.
The branch supplies both the vacuum and the projected colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology
open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144
open Letter.Period.Magnetic.Report (Step)
open Calibration.Parent.Seed

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U₀ C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
variable {A : Type} [Fintype A] {T₁ : Reader (A × Tag.Bits)}
    {σ α β ε : ℝ} {m : ℕ} {B : Display hν S₀ p₀ sp y M w L U₀ C₀}
variable {R : Register B T₁ σ α β} (Z : Block R m)
    (ρ : Group3 →* Equiv.Perm A) (hε : 0 < ε)
    {K : Reference.Channel (width m) (A × Tag.Bits)} (hc : Meet.Mixing.Interior K)

local notation "Λ" => (A × Tag.Bits)
local notation "X₀" => R.supply
local notation "F₀" => R.supply.atWidth R.θ R.small
local notation "op₀" => Calibration.High.Supply.replacement (F₀) R.gap sp R.k
local notation "π₀" => Letter.Period.Magnetic.Initial.Orbit.project (bits ρ)
local notation "r₂" => Subtype.val (scale B.X.F R.ℓ)

open Support (Space toSlot)
open Letter.Period.Magnetic.Recovery (Exterior)
open Calibration.High.Interpret (Stamp)

variable {Z ρ hε hc} (c : Signal Z ρ hε hc)
local notation "in₀" => c.U (Calibration.High.Supply.base F₀)
local notation "word₀" => Precision.Chart.Child.word R.ℓ c.S.grading
  B.X.h.upper B.X.h.fit.one R.θ in₀
local notation "signal" => Menu.fixed op₀ Tag.mark R.gap.positive hε
  (one_pos.trans_le Z.one) in₀ c.limited c.margin
local notation "room₀" => Calibration.High.Supply.h (F₀)

theorem Signal.null_curve (hσ : Δ+2*σ ≤ 3) (hv : r₂/2 < 1/2)
    (hclear : ∀ i, Precision.Chart.Child.clearance B.X.F r₂ m Z.j Z.i (B.X.F.ends.inner i))
    {γ : ℝ → Table.Map B.X.F.Tone} (h₀ : γ 0 = R.supply.base) (ha : AnalyticAt ℝ γ 0)
    (hm : ∀ᶠ τ in 𝓝 (0:ℝ), ∃ T : Stamp R.supply.h R.supply.m.a R.supply.o (γ τ),
       R.supply.Magnetic σ R.k (γ τ) T)
    (e : low Q Δ B.cutoff) :
    ∃ f : ℝ → Space B.X.F (r₂/2) r₂ {0}, AnalyticAt ℝ f 0 ∧
      f 0 = (show Space B.X.F (r₂/2) r₂ {0} from c.z.source e) -
        ∑ a, c.z.Y.probe a e • word₀ a ∧
      ∀ᶠ τ in 𝓝 (0:ℝ), ∀ W, Exterior B.X.F (r₂/2) W →
        Slot.pairing B.X.h.fit.one hv R.θ W B.X.o
          (B.X.F.widen R.μ.val R.θ.val (γ τ)) (toSlot r₂ (f τ)) = 0 := by
  have hd : 3 ≤ B.d := by linarith only [B.height,Nat.cast_nonneg (α := ℝ) M]
  have ho := Precision.Chart.Child.orbit c.branch
  rw [c.width_eq,c.op_eq] at ho
  exact Precision.Chart.Child.sampled_column (X := R.supply) (s := signal)
    (h := room₀) (hw := R.less.le) (ℓ := R.ℓ) (m := m) (j := Z.j) (i := Z.i)
    (b := 0) (k := Z.a+Z.n+R.ℓ-Z.i) (k₀ := R.k)
    (y := γ) c.z c.S.grading hv sp R.gap hd hσ rfl ho.1 ho.2 hclear Z.slot
    (Nat.sub_pos_of_lt Z.late).ne' h₀ ha hm e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
