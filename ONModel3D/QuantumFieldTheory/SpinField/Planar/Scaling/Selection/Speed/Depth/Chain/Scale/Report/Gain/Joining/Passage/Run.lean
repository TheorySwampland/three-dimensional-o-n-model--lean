module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Words
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Orbit
import Mathlib.Tactic.Positivity

/-! The power of the volume estimate is fixed before choosing the
comparison slopes. Both slope choices are uniform along the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)
open Joining.Projection (Certified Bounds forcing)
open Joining.Transport (rate target allowance)
open Real (log)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M n L₀ : ℕ} {a₀ a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A}
    {x : Process β a t s} {B d c P Q : ℝ}

open Spectrum (Base Band)
open Seed (Tariff)
open Trial (Whole)

variable {u : Extent m a B d c} {y : Base β K q} {o : Entrance x a₀}
    {τ : Tariff} {e E C R H N : ℝ}

local notation "Y₀" => x.orbit y.respects o.vector
local notation "Z₀" => forcing y.strict y.strict J b s a.j
local notation "Z₁" => y.project Z₀
local notation "X₀" => target x.strict q B u.D Y₀

variable {g G₀ p Z : ℝ}

/-- The inspection constants and the terminal annulus constants may
differ. The two estimates must use the same incoming process. -/
def Run (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (a₀ a : Bounds)
    (t : Carrier.Balance.Track A r J b G) (s : List (Stage (Word A m × U)))
    (τ : Tariff) (M L₀ : ℕ) (e E c C p Z P Q : ℝ) (q : Letters A) : Prop :=
  ∃ y : Base β K q, ∃ x : Process β a t s, ∃ o : Entrance x a₀,
    Incoming y o τ e E c C ∧ Growth.Inspected x L₀ p Z ∧
    Precision.VolumeAt x.strict y.strict (width m) (M+1) P ∧ Precision.RowsAt x (width m) M Q

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem run_limit (hK : Respects β K) (hm : 1 ≤ m) (hM : 1025 ≤ M)
    (hτ : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e)
    (hc : 0 < c) (hC : 0 ≤ C) (hp : 0 < p) (hZ : 0 < Z)
    (hP : 0 < P) (hQ : 0 ≤ Q) (L₀ n : ℕ) (hg : 0 < g) (hG : 0 < G₀)
    (hc' : Meet.Mixing.Interior K) :
    ∃ α > (0:ℝ), ∃ L > (0:ℝ), ∀ {q : Letters A},
      Run β K a₀ a t s τ M L₀ e E c C p Z P Q q →
      (∀ y : Base β K q, Nonempty (Band y 8 n g G₀)) →
      ∃ W, Realized β a₀ a t s hc' τ e E α L q W := by
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  obtain ⟨d,hd,R,hR,horbit⟩ := Experiment.orbit (a := a) (t := t) (s := s)
    hK hm hp hZ L₀ he E a₀
  obtain ⟨u⟩ := extent m a hB hd hc
  have hH := add_pos_of_pos_of_nonneg (mul_pos hP u.Tpos) hQ
  obtain ⟨α,hα,L,hL,hreal⟩ := u.realizations (K := K) (β := β)
    (t := t) (s := s) (a₀ := a₀) (E := E)
    hB hc hC hd hR hH hτ hc₀ he hM n hg hG
  refine ⟨α,hα,L,hL,?_⟩
  rintro q ⟨y,x,o,h,hi,hv,hr⟩ hband
  have hbox : Precision.Volume x.strict y.strict (width m) (M+1) := ⟨P,hP,hv⟩
  exact hreal h (u.supply hB hP.le hQ hv hr) (horbit x hi o h.decays)
    (Experiment.words (hbox.boxes hB) hB (by omega)) (hband y).some

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
