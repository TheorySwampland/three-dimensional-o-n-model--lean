module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Tested

/-! Only the eighth-moment band is needed to obtain a realized
potential. Higher orders are requested later for the same potential. -/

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
open History (Matches)
open Tier (Symmetric)

variable {l : Filter ℕ} {z : ℕ → Letters A} {τ : Tariff}
    {hc : Meet.Mixing.Interior K} {e E p Z C κ : ℝ}

theorem Tested.base (h : Tested β K a₀ a t s τ M L₀ e E p Z P Q q) :
    Base β K q := by
  obtain ⟨y,_⟩ := h
  exact y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem realized_eventually (hK : Respects β K) (hm : 1 ≤ m) (hM : 1025 ≤ M)
    (hτ : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e)
    (hp : 0 < p) (hZ : 0 < Z) (hP : 0 < P) (hQ : 0 ≤ Q) (hr : r.kernel = rule hc 0)
    (h : ∀ᶠ i in l, Tested β K a₀ a t s τ M L₀ e E p Z P Q (z i)) (g : Bands β K l z) :
    ∃ α > (0:ℝ), ∃ L > (0:ℝ),
      ∀ᶠ i in l, ∃ W, Realized β a₀ a t s hc τ e E α L (z i) W := by
  obtain ⟨n,f,hf,F,hF,hband⟩ := g 8 (by decide)
  obtain ⟨C,hC,hc'⟩ := runs (β := β) (a₀ := a₀) (a := a) (t := t) (s := s)
    (e := e) (E := E) (τ := τ) hm (by omega : 0 < M) hp hZ L₀ hP hQ hr
  obtain ⟨α,hα,L,hL,hreal⟩ := run_limit (a₀ := a₀) (a := a) (t := t) (s := s)
    (E := E) hK hm hM hτ hc₀ he (half_pos hp) hC.le hp hZ hP hQ L₀ n hf hF hc
  refine ⟨α,hα,L,hL,?_⟩
  filter_upwards [h,hband] with i hi hb
  exact hreal (hc' hi) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
