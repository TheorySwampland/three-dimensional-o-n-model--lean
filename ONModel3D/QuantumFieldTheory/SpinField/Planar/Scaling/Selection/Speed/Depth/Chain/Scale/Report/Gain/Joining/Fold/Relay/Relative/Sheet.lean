module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Certificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same transfer estimate for the preceding report and for every inner template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Network
open Network.Eliminate (low)
open Relay.Layout (Context Readout wall level precision Leg)
open Real (exp)
open scoped Classical Topology Matrix

attribute [local instance] Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 1750000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

local notation "Y" => h.plan.panel h.interior P
local notation "W" => wall L B R r
local notation "z₀" => center 0 L p
local notation "χ" => precision t.u
local notation "E" => t.u.γ*(8*t.D+1)*t.u.cap
local notation "X₀" => Short.inner hν R (Flow.Mark.Book.unit t.book) t.book.base t.book.left
local notation "Z₀" => Short.outer hν R (Flow.Mark.Book.unit t.book) t.book.base t.book.right
local notation "S₀" => h.system Q f g

namespace Certificate

variable (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)
include c

omit [Nonempty A] [DecidableEq κ] in
theorem large (i : ℕ) : n₀ ≤ W i := by
  have hB : 1 ≤ B := Nat.one_le_cast (α := ℝ) |>.mp
    (by rw [← h.plan.ratio]; linarith only [h.plan.large])
  exact c.threshold.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB (Nat.zero_le i)))

omit [DecidableEq κ] in
theorem move (hi : i < n) :
    Residual Q (Y (i+1)).kernel (Y i).kernel P z₀ (W i) t.η :=
  ring h.plan h.interior P c.resolves c.repeated c.measured c.quiet c.residual hi.le (c.large i)

omit [DecidableEq κ] in
theorem transfer (hi : i < n) (z : κ) (a : (h.inside hi.le (f i) (g i) z).ι) :
    Residual Q (Y (i+1)).kernel ((h.inside hi.le (f i) (g i) z).p a) P z₀ (W i) t.η :=
  Relative.residual h.plan h.interior P c.resolves c.repeated c.measured c.quiet c.residual hi.le
    (c.large i) (h.frontBundle hi.le z a).uses

theorem indexed (hi : i < n) :
    (S₀).Measured i (Y (i+1)).kernel (Y i).kernel t.k t.r t.u.δ t.u.γ E
      t.η t.u.cap t.u.H (Y i).region (Y (i+1)).region
      (Cut.Lattice.gate e t.ν (X₀ (W i)) (Z₀ (W i)))
      (h.inside hi.le (f i) (g i)) (h.outside hi.le (f i) (g i)) :=
  (h.measured t hi f g P c.budget c.precision c.first c.second c.stable (c.leg i hi)
    hν c.measured (c.accuracy i hi) (c.height i hi) c.nonneg c.slack.gram).2

end Certificate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
