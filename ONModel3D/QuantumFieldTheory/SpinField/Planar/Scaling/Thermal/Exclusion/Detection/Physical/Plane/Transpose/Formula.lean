module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Dual
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate

/-! After translating the two slots, their readings are the original
kernel and its transpose at equal distances from the given plane.
Only the explicit normalization of the upper slot survives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive Detection.Positive.Cross
open Detection.Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Wall (Pair vacuum)
open Wall.Separation (fieldMeasure)
open Delete.Exterior (Motion PointField planeSignal radius_limit)
open Axial (far conjugate)
open Primary (point)
open scoped Topology InnerProductSpace

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N} {H : Sector P Γ}
    {Y : H.Family C R} {k : Label Γ} {m : ℕ} {δ : ℝ} {L : Filter (ℕ × ι)}
    {A : Frame P l} {d e : ℝ} {K J : Family N Axial.width}

theorem shift_integral (a : ℤ) (X : SpinConfiguration 2 → ℝ) :
    (∫ σ, X (shift (Pi.single 2 a) σ) ∂vacuum) = ∫ σ, X σ ∂vacuum := by
  let b := (Pi.single 2 a : Site)
  have hi : Function.LeftInverse (shift (N := 2) (-b)) (shift b) := by
    intro σ
    rw [Stiffness.Stem.shift_shift,add_neg_cancel]
    exact funext fun i => congrArg σ (zero_add i)
  exact (Transfer.phase.stationary b).integral_comp
    ((continuous_shift b).measurableEmbedding hi.injective) X

theorem stack (a b : ℤ) (σ : SpinConfiguration 2) :
    shift (Pi.single 2 b) (shift (Pi.single 2 a) σ) = shift (Pi.single 2 (a+b)) σ := by
  rw [Stiffness.Stem.shift_shift,Pi.single_add]

variable (hr : Ready Y k m) (hn : Tendsto N l atTop) (hδ : 0 < δ)
    (hm : 2*δ < far m) (hl : L ≤ atTop.curry l)
include hr hn hδ hm hl

theorem translated (t : ℝ) (a : Label Γ) :
    ∀ᶠ z in L,
      let c : ℤ := height t (N z.2)
      let n := ⌊δ * N z.2⌋₊
      let d := P.bottom (H.charge a)
      let K := (Y a).K
      (∀ σ, (transported Y k m t δ z a.val).X σ = far m ^ (2*d) *
        point d (conjugate K) z.1 z.2 (shift (Pi.single 2 (c+n)) σ)) ∧
      (∀ σ, (transported Y k m t δ z a.val).Y σ =
        point d K z.1 z.2 (shift (Pi.single 2 (c-n)) σ)) := by
  filter_upwards [transported_spec hr hn hδ hm hl t a.val,Eventually.filter_mono hl (hr a),
    (hr.spans hn hδ hm a.val).filter_mono hl] with z hz hu hv
  dsimp only at hz hu ⊢
  rw [hz.1,hz.2.1,pairs,hv.exchange_eq.1,hv.exchange_eq.2]
  refine ⟨fun σ => ?_,fun σ => hu.1 _⟩
  rw [shiftRead,ContinuousMap.coe_mk,hu.2,Axial.shifted_eq,Axial.origin,stack,
    sub_add_cancel]
  rfl

theorem translated_mean (t : ℝ) (a : Label Γ) :
    Tendsto (fun z => ∫ σ, (transported Y k m t δ z a.val).X σ ∂vacuum) L (𝓝 0) ∧
    Tendsto (fun z => ∫ σ, (transported Y k m t δ z a.val).Y σ ∂vacuum) L (𝓝 0) := by
  have he := (hr a).mean hn (H.positive a) ((Y a).point.preparation (H.positive a).le)
    (Y a).adj (H.equal a)
  have hv := (transported_spec hr hn hδ hm hl t a.val).and
    ((hr.spans hn hδ hm a.val).filter_mono hl)
  constructor
  · refine (he.2.mono_left hl).congr' ?_
    filter_upwards [hv] with z hz
    dsimp only at hz ⊢
    rw [hz.1.1,pairs,hz.2.exchange_eq.1]
    exact (shift_integral _ _).symm
  refine (he.1.mono_left hl).congr' ?_
  filter_upwards [hv] with z hz
  dsimp only at hz ⊢
  rw [hz.1.2.1,pairs,hz.2.exchange_eq.2]
  exact (shift_integral _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
