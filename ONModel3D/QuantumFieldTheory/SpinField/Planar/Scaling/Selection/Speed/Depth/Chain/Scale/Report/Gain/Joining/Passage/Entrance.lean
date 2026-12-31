module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Initial

/-! The microscopic alphabet contains the whole group of
daughters. Its first transition is the original private kernel,
and the corrected trajectory starts with this actual prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage Matches predicted)
open Carrier.Contact (Words Follows)
open Carrier.Balance (Book Track NormLE)
open Joining.Projection (Certified Bounds forcing)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j k M C₀ L₀ k₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {W : Hilbert q} {d D c C K₀ c₀ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)

variable {β : Group3 →* Equiv.Perm A}

open Trial (Whole)
open History (single initial)
open Tier (zeroMean)
open Seed (Tariff)

variable {a₀ : Bounds} {τ : Tariff} {e E : ℝ}

structure Entrance (x : Process β a t s) (a₀ : Bounds) where
  law : Letters (Word A m)
  strict : Trace.Strict law
  fit : Certified a₀ strict (x.strict 0) (r.kernel ∘ single)
    (J ∘ single) b (History.initial s)
  potential : ∀ n, Word (Word A m) n → ℝ

def Entrance.vector {x : Process β a t s} (y : Entrance x a₀) : Hilbert (x.law 0) :=
  y.fit.initial y.potential

def Reached (β : Group3 →* Equiv.Perm A) (a₀ a : Bounds)
    (t : Carrier.Balance.Track A r J b G) (s : List (Stage (Word A m × U)))
    (hc : Meet.Mixing.Interior K) (τ : Tariff) (e E d D : ℝ) (q : Letters A)
    (W : Hilbert q) : Prop :=
  ∃ (x : Process β a t s) (y : Entrance x a₀),
    Whole y.law y.potential τ.M τ.core τ.start τ.K τ.k τ.c ∧
    Decays y.law 2 e E y.potential ∧ Output x y.vector d D hc q W

theorem whole_uniform (a₀ a : Bounds) (t : Carrier.Balance.Track A r J b G)
    (s : List (Stage (Word A m × U))) (τ : Tariff) (hM : 3 ≤ width m)
    (hK : 0 ≤ τ.K) (hc₀ : 0 < τ.c) (he : 0 < e) (hd : 0 < d) (E D : ℝ) :
    ∃ M ≥ (3:ℕ), ∃ C L : ℕ, ∃ P : ℝ, ∃ k : ℕ, ∃ c > (0:ℝ),
      ∀ {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
        {q : Letters A} {W : Hilbert q} (hq : Trace.Strict q),
      Reached β a₀ a t s hc τ e E d D q W → Whole q (canon hq W) M C L P k c := by
  let u := a₀.settings (Word A m) U 0 (History.initial s).length he hd (E+E) D
  let v := a.settings A U m s.length (half_pos hd) hd (D*exp d*(1-exp (-(d/2)))⁻¹) D
  obtain ⟨M,hM',C,L,P,k,c,hc',hu⟩ := linked_whole (U := Word A m) (V := A)
    u v τ.M τ.core τ.start τ.k hM hK hc₀
  refine ⟨M,hM',C,L,P,k,c,hc',?_⟩
  rintro β K hc q W hq ⟨x,y,hw,hf,h⟩
  have hfirst := y.fit.first_link he hd hf (h.uniform 0)
  have hall := hu β y.law (zeroMean y.law y.potential) x.law
    (fun i => canon (x.strict i) (x.run y.vector i))
    (Projection.zero_whole hw) hfirst (x.links y.vector hd h.uniform) y.fit.fine
    (fun i => (x.fit i).fine) x.strict x.symmetric
  exact whole h.words hq (Contact.canon_tendsto x.strict hq h.words h.vectors) (.of_forall hall)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
