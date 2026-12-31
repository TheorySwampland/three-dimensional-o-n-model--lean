module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Process

/-! Recover full convergence after dropping a single initial value.
Finite action averages keep the limit on the same alphabet. -/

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


variable {p : ℕ → Letters A} {V : ∀ i, Hilbert (p i)}

omit [Nonempty A] in
theorem follows_of_succ (h : Follows atTop (fun i => p (i+1)) q (fun i => V (i+1)) W) :
    Follows atTop p q V W := by
  intro ε hε
  obtain ⟨S,F,H,ht,hv,hw⟩ := h ε hε
  refine ⟨S,fun i => F (i-1),H,fun x => (ht x).comp (tendsto_sub_atTop_nat 1),?_,hw⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hv
  refine eventually_atTop.2 ⟨N+1,fun i hi => ?_⟩
  cases i with
  | zero => omega
  | succ i => exact hN i (by omega)

omit [Nonempty A] in
theorem follows_average (hw : Words atTop p q) (h₀ : ∀ i, Trace.Strict (p i)) (hq : Trace.Strict q)
    (hs : ∀ i, Symmetric β (p i)) (hd : 0 < d) (hf : Follows atTop p q V W)
    (hu : ∀ i, Tier.Slim (h₀ i) 2 d D (V i)) :
    Follows atTop p q (fun i => recycle β (h₀ i) (V i)) (recycle β hq W) := by
  refine Contact.follows_layers (f := fun i => average β (canon (h₀ i) (V i)))
    (g := average β (canon hq W)) (D := D*exp d*(1-exp (-(d/2)))⁻¹)
    hw h₀ hq (k := 1) le_rfl (half_pos hd) (.of_forall fun i => ?_) ?_
  · exact (hs i).average_decays (h₀ i) (by decide) ((hu i).decays (by decide) hd)
  intro n y
  simp only [Tier.average_apply]
  exact (tendsto_finsetSum _ fun _ _ => Contact.canon_tendsto h₀ hq hw hf n _).const_mul _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
