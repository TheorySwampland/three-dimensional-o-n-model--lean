module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Advance

/-! A finite conditional reading of the one-step prediction is
determined by its pairings with words. Thus continuity of local
coordinates suffices to pass the prediction matrix to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}


open Spectrum (Base Band Admitted Damping)
variable {x : Base β K p} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α P R H : ℝ} {z : F}

open Carrier.Contact (Words Follows)
open Speed.Depth.Radial.Magnetic.Actual.Pin (op_limit)

namespace Frame

variable {f : Frame x F} {N : ℕ} {u : f.Coordinates a N C} {M : F →L[ℝ] F}

variable {ι : Type} {l : Filter ι} {q : ι → Letters A} {y : ∀ i, Base β K (q i)}
    {g : ∀ i, Frame (y i) F} {v : ∀ i, (g i).Coordinates a N C} {R₁ : ι → F →L[ℝ] F}

def LocalLimit (l : Filter ι) (u : f.Coordinates a N C)
    (v : ∀ i, (g i).Coordinates a N C) : Prop :=
  ∀ (r : ℕ) (G : ι → Word A r → ℝ) (G₀ : Word A r → ℝ),
    (∀ z, Tendsto (fun i => G i z) l (𝓝 (G₀ z))) →
      Tendsto (fun i => (v i).read r ((Hilbert.tests (q i)).expand (box r) (G i))) l
        (𝓝 (u.read r ((Hilbert.tests p).expand (box r) G₀)))

omit [Nonempty A] in
theorem observe_as_word (u : f.Coordinates a N C) (V : Hilbert p) (r : ℕ) :
    u.observe V r = u.read r ((Hilbert.tests p).expand (box r)
      (fun z => (Hilbert.sample p x.strict).average (box r) z V)) :=
  congrArg (u.read r) ((Hilbert.sample p x.strict).localize_apply (box r) V)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
omit [Nonempty A] in
theorem LocalLimit.observe (h : LocalLimit l u v) (hp : Words l q p)
    {V : ∀ i, Hilbert (q i)} {W : Hilbert p} (hV : Follows l q p V W) (r : ℕ) :
    Tendsto (fun i => (v i).observe (V i) r) l (𝓝 (u.observe W r)) := by
  simp only [observe_as_word]
  exact h r (fun i z => (Hilbert.sample (q i) (y i).strict).average (box r) z (V i))
    (fun z => (Hilbert.sample p x.strict).average (box r) z W) fun z =>
    ((hp (box r) z).inv₀ (x.strict _ z).ne').mul
      ((Contact.follows_word (box r) z).inner hp hV)

theorem prediction_follows [l.NeBot] (hp : Words l q p) (hk : 2 ≤ k) (hc : 0 < c)
    (hv : ∀ i, (g i).Crude k c B e)
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z)) (z : F) :
    Follows l q p (fun i => (y i).step ((g i).seed z)) (x.step (f.seed z)) := by
  let P := B*exp e*‖z‖
  refine Carrier.Spin.Signal.follows_step hp hp (fun i => (y i).strict)
    (fun i => (y i).strict) x.strict (fun i => (y i).homogeneous) x.homogeneous x.fixed
    (k := 1) le_rfl (half_pos hc) (D := P*exp c*(1-exp (-(c/2)))⁻¹)
    (.of_forall fun i => ?_) (.of_forall fun i => ⟨(y i).fixed,rfl⟩) (ha z)
  have ht := hv i 1 z
  rw [pow_one,Nat.cast_one,mul_one] at ht
  exact (slim_lower ht (by omega) hk).decays (by decide) hc

theorem continuous_operator [FiniteDimensional ℝ F] [l.NeBot] (hp : Words l q p)
    (hC : 0 ≤ C) (hc : 0 < c) (hk : 2 ≤ k) (hv : ∀ i, (g i).Crude k c B e)
    (h : Reads u M) (h' : ∀ i, Reads (v i) (R₁ i)) (hl : LocalLimit l u v)
    (ha : ∀ z, Follows l q p (fun i => (g i).seed z) (f.seed z)) :
    Tendsto R₁ l (𝓝 M) :=
  operator_limit hC hc hk hv h h'
    fun z => hl.observe hp (prediction_follows hp hk hc hv ha z)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
