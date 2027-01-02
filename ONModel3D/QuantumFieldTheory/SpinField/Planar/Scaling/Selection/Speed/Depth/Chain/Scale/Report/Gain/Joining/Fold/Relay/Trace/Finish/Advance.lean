module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Finish.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Move the stored first moment to the target shell using the physical residual and the free forward estimate at the previous wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor Word)
open Network.Eliminate (low)
open TreeJet (Kernel Model)
open Relay.Layout (Context Readout precision)
open Relay.Relative (Certificate)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Real (exp)
open PowerSeries (coeff)
open scoped Classical Topology

attribute [local instance] Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε σ α M H : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

local notation "Y" => h.plan.panel h.interior P
local notation "χ" => precision t.u
local notation "S₀" => h.system Q f g

open Relay.Layout (Placed wall level)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
variable {d : ℕ} {u z T v : ℝ}
    {X : (↥(Layout.domain m j) → A) → Direction}

omit [DecidableEq κ] in
theorem advance (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)
    (hi : i ≤ n) (a : Placed m N j d p)
    (hd : 6*(Layout.level F.ratio r i).val ≤ d)
    (hu : 0 ≤ u) (hw : (d:ℝ)^3 ≤ u*volume B r.val i)
    (hx : Output Q (Y i) t.k t.r (volume B r.val i) X T v z) :
    Output Q (panel a h.interior P) t.k t.r ((d:ℝ)^3) X (3*T) (v+t.η*T)
      (3*(u*(t.u.M₀*z)+(d:ℝ)^3*(t.η*T))) := by
  have ⟨ha,hb⟩ := bounds (L := L) h.plan hd
  have ⟨hs,hp⟩ := reach (P := P) (hc := h.interior) h.plan hi a ha c.budget c.first
  have hB : 1 ≤ B := Nat.one_le_cast (α := ℝ) |>.mp (by
    rw [← h.plan.ratio]
    linarith only [h.plan.large])
  have hn : n₀ ≤ width L*d := c.threshold.trans ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right hB (Nat.zero_le i))).trans hb)
  have hres : TreeJet.Residual Q (a.sample h.interior) (Y i).kernel P
      (Stress.Fixed.Construction.Mesh.Root.Block.center 0 L p) (width L*d) t.η :=
    TreeJet.Physical.Residual.enlarge
      (c.resolves h.interior P Q c.repeated c.measured c.quiet a (by omega) hn
        ((Relative.uses h.plan h.interior P hi).mono hs)) c.residual
  have ht := t.u.tuning.room
  refine step (Q := Q) (P := Y i) (T := panel a h.interior P) hx (hs.trans (Finset.coe_subset.mpr Layout.nested)) hp ht.1.le ht.2 t.small
    (zero_le_one.trans t.u.forward.1) hu (by positivity) hw ?_
  intro y hy
  rw [h.plan.reference h.interior P hi]
  exact hres.mass (h.plan.wall_pos L ((Nat.sub_le i 1).trans hi))
    ((h.plan.previous_le L i).trans hb) t.u.forward (h.plan.housed h.interior P hi) y
    (by obtain ⟨_,he,_⟩ := hx; exact he.link.left.nonneg) hy (width L*d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Finish
end
