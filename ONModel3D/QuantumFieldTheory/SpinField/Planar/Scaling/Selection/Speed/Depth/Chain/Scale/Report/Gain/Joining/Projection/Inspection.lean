module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TerminalRate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Limit

/-! Two families of finite tests. The first concerns an intermediate
stage of disclosure. The last observes the actual terminal letters
and allows a central block instead of a single letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open History (Stage Disclosure origin)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine group)
open Tile (experiment format contain)
open Carrier.Contact (Words)

variable {A B U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {m n N j L₀ : ℕ} {d D κ δ : ℝ}
    {p : Letters A} {hp : ∀ S y, 0 < entries p S y} {K : Word A m → Law U}
    {b : U → B} {l : List (Stage (Word A m × U))}

def costAt (d D : ℝ) (n : ℕ) := D*(1+(n:ℝ))^3*exp (-(d*n))

structure Inspected (hp : ∀ S y, 0 < entries p S y) (K : Word A m → Law U)
    (b : U → B) (l : List (Stage (Word A m × U))) (j L₀ : ℕ) (d D : ℝ) : Prop where
  grade : ∀ L R : ℕ, ∀ h : 1 ≤ R, max 1 L₀ ≤ L → L ≤ R →
    ∀ t (u : Draw.Task l.length R), u.2.val ∈ box (3*R+2*L) →
      Deep (experiment (contain m h) hp K).mass
        ((format (contain m h) l b K (Tile.phase j R l.length)).ports j t u)
        u.2.val 0 L (costAt d D L)
  last : ∀ {w n N : ℕ}, n ≤ N → 2*w+32 ≤ n → L₀ ≤ n-4 →
    Deep (historyLaw hp K N).mass (Joining.Shield.coarse (b ∘ Prod.snd))
      0 w (n-4) (costAt d D (n-4))

theorem deep_limit {ι X : Type} [Fintype X] {L : Filter ι} [L.NeBot]
    {P : ι → Law X} {Q : Law X} {v : Site} {T : Ports X} {a c : ℕ} {B : ℝ}
    (h : ∀ x, Tendsto (fun i => (P i).mass x) L (𝓝 (Q.mass x)))
    (hb : ∀ᶠ i in L, Deep (P i).mass T v a c B) : Deep Q.mass T v a c B := by
  intro A Y Z _ f a g ht
  exact le_of_tendsto (Trace.cost_limit (q := fun i => (P i).mass)
    (fun x _ => h x) (fun x _ => Q.positive x) f a g) (hb.mono fun _ hi => hi f a g ht)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
