module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Step

/-! One base row and its coordinate variations for every exterior
observation. Each row is evaluated on the full authorized region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Buffer

open Network Network.Flow Finset Function
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Report (Step Active Mode tile center zone vacuum site site_mem site_inj)
open Initial.Place (act stack_mem)
open Mark.Tree (nodes)
open Packing (Grid)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {m M N : ℕ}
    {u t γ Δ σ : ℝ} {η : Wide}
    {v₀ : ℝ} (p : Buffer F m u v₀ t) {Ω : Type*}

local notation "E" => Mass F u
local notation "I" => { i // i ∈ zone m t }

def table (z : Ω → A) (h : Room F u η γ) (o : F.Tables)
    (C : Screen F u Ω) (U : A → E) (V : Ω → Children A E m) (hv : ∀ ω i, ∑ a, V ω i a = 0) :
    Exterior Ω A E m where
  base ω := Array.extend (zone m t) (z ω)
    (Array.row (p.b.test η h.fit.one (C.observe h o ω)) (fun _ => U))
  source := V
  variation ω i := Array.change (zone m t) (z ω) (p.test i η h.fit.one (C.observe h o ω)) U (V ω i) i
  test := C.observe h o
  centered ω i := Array.centered _ (z ω) _ U _ (hv ω i) i

variable (S : Step F u Δ σ m A Θ) (s : Active m S.r)
    (j : Fin s.val.card → Mode A) (k : Fin s.val.card)

open Physical.Block (lift lift_injective)

variable (B : Bands F m M N u) (hu : 1/3 ≤ u) (he : S.r + (tile F m M).val*u ≤ u)
    {h : Room F u η γ} {o : F.Tables} {v : Table.Map F.Tone}
local notation "Y" => fan S B hu he s j k

theorem initial_read (ht : S.r ≤ t) (hm : 1 ≤ M) (hc : 2 ≤ S.clearance)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (U : A → E) (hu₀ : ∑ a, U a = vacuum F u η) (hr : Release.Colors h o S v U)
    (z : Ω → A) (C : Screen F u Ω) (V : Ω → Children A E m) (hv : ∀ ω i, ∑ a, V ω i a = 0)
    (ω : Ω) :
    p.w.start (fan S B hu he s j k) η h.fit.one hm (C.observe h o ω) (Release.live S s j v U)
        (input S.mark (j k) (V ω (site s.val k))) =
      ∑ w, (p.table z h o C U V hv).variation ω (site s.val k) w * symbol S.mark s.val j w := by
  let Q := V ω (site s.val k)
  let a := fun i x => Report.read S.mark x (j i)
  have hf := lift_injective S s ht
  have hh := p.initial_insert (hA := h.fit.one) Y hm
    (L := C.observe h o ω) ⟨_,fun _ => rfl⟩
    (Symmetry.Cube.permutes h o (C.cover ω) hi) hf (fun _ => rfl)
  have hx := Array.observe (zone m t) (z ω) (p.test (site s.val k) η h.fit.one (C.observe h o ω)) U Q hh hf hu₀ k a
  have hy : input S.mark (j k) Q = Array.mix Q (a k) := by
    rw [input,_root_.sum_apply]
    rfl
  have hz := live_step S B hu he s j k p.w hm h o (C.cover ω) hi hc hr (input S.mark (j k) Q)
  rw [hy] at hz
  rw [show input S.mark (j k) (V ω (site s.val k)) = _ from hy]
  exact hz.trans hx.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Buffer
end
