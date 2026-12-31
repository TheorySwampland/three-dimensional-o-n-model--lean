module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Channel

/-! The input may already have been averaged over the cubic
group. Before the next such average, the raw output contains
the original stationary source on each fixed box. -/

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
    {m j k : ℕ} {a : Bounds} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))}
    {ι : Type*} {l : Filter ι} {L : ι → Channel (width m) A}
    {hs : ∀ i, Meet.Mixing.Interior (L i)}
    {p p' : ι → Letters A} {q : Letters A}
    {hp : ∀ i S y, 0 < entries (p i) S y} {hp' : ∀ i S y, 0 < entries (p' i) S y}
    {V : ∀ i, Hilbert (p i)} {V' : ∀ i, Hilbert (p' i)} {W W' : Hilbert q}

def Recorded (μ : Balance.Schedule) (r : Tier.Route A (Word A m)) {q : Letters A}
    (hq : Trace.Strict q) (k : ℕ) (d D : ℝ) (Z : Hilbert q) : Prop :=
  NormLE q k D Z ∧ ∀ n : ℕ, NormLE q k (D*exp (-(d*n)))
    (Z - centered q n (Balance.source μ r q q hq hq n))

theorem from_history [l.NeBot] (t : Carrier.Balance.Track A r J b G) (hr : r.kernel = rule hc 0)
    (hm : Matches s J G) (ht : Approaches l hs hc)
    (h : ∀ i, Certified a (hp i) (hp' i) (rule (hs i) 0)
      (History.retarget t (rule (hs i) 0)) b s)
    (hw : Words l p q) (hw' : Words l p' q)
    (hv : Follows l p q V W) (hv' : Follows l p' q V' W')
    (hh : Homogeneous q) (hq : Trace.Strict q) (hf : K.push q = q)
    (he : ∀ i, (L i).push (p i) = p' i)
    (hstep : ∀ i, V' i = Carrier.advance (h i).fine (hp i) (he i) (V i) +
      forcing (hp i) (hp' i) (History.retarget t (rule (hs i) 0)) b s a.j) (hk : 2 ≤ k) :
    Recorded (Carrier.Balance.Phase.schedule a.j) r hq k (a.decay k)
      (2*a.amount A U m s.length k) (W' - Carrier.advance hh hq hf W) := by
  have hk' : 0 < k := by omega
  have hA := transfer_step ht hw hv (fun i => (h i).fine) hh hp hq he hf
  have hZ := (tests hw' hv').sub hA
  refine ⟨hZ.moment hw' hp' hq hk' (.of_forall fun i => ?_),fun n => ?_⟩
  · rw [hstep,add_sub_cancel_left]
    exact ((h i).centered hk).2.1.whole
  have ht' (w : Word A m) (y : A) :
      Tendsto (fun i => (rule (hs i) 0 w).mass y) l (𝓝 ((r.kernel w).mass y)) := by
    rw [hr]
    exact ht w y
  have hm' := History.retarget_predicted (H := fun i => rule (hs i) 0) t hm
    (Carrier.Balance.Phase.schedule a.j) hw hw' hp hp' hq ht' n
  have hz := hZ.sub (tests hw' (centered_limit hw' hm'))
  exact hz.moment hw' hp' hq hk' (.of_forall fun i => (h i).equation (he i) (hstep i) hk n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
