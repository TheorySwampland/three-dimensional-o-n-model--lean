module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Finite.Table

/-! The initial alphabet and all subsequent private atoms are read on the
same finite trial used to extract the microscopic input law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

open Shield.Frontier (Display)

theorem Frame.full_of_slots (v : Frame e D U r) (a : ↥(box N) ↪ e.index)
    (h : ∀ z, e.book.level (a z) = v.time)
    (u : ∀ z, e.localType (a z) → U)
    (ha : ∀ w z, v.atom w z.val = u z (w (a z)))
    (hd : ∀ σ w z, Image (e.book.kernel (a z) σ w) (v.localLaw N w z) (u z)) :
    v.Full N := by
  refine ⟨⟨a,h,u,ha,fun σ w z f => (hd σ w z).mean f,?_⟩⟩
  intro x y hxy
  funext z
  unfold Frame.localLaw
  rw [v.past x y hxy]

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {q : ℕ → Letters B} {hq : ∀ j S y, 0 < entries (q j) S y}
    {H : ℕ → Word B m → Law B} {s : List (Stage (Word B m × U))}
    {u : ∀ j, ℕ → (E₀ j).State → Site → U}

variable {o : ∀ j, Frame (E₀ j) (Word B m) U 0}
    {p : Letters (Word B m)} {hp : Trace.Strict p}

theorem first_of_trial {Ω : ι → Type} [∀ j, MeasurableSpace (Ω j)]
    (a : ∀ j, Seed.Experiment (Word B m) (Ω j)) (u : ∀ j, Ω j → (E₀ j).State)
    (hd : ∀ j, Display (a j).μ.toMeasure (u j) (E₀ j).mass)
    (hv : ∀ n, ∀ᶠ j in l, ∀ ω, Seed.read (a j).report 0 n ω = (o j).atBox n (u j ω))
    (hl : Seed.Arrives l (fun j => (a j).law) p)
    (hc : ∀ N, ∀ᶠ j in l, (o j).Full N)
    (hk : ∀ j z, (o j).kernel z = J ∘ History.single)
    (hr : ∀ N, ∀ᶠ j in l, ∀ w (z : ↥(box N)),
      (E₀ j).read 0 w z.val = b ((o j).atom w z.val)) :
    First l E₀ o t hp := by
  refine ⟨hc,?_,hk,hr⟩
  intro n g _
  have ha := tendsto_finsetSum univ fun x _ => (hl 0 n x).mul_const (g x)
  refine ha.congr' ?_
  filter_upwards [hv n] with j hj
  rw [← ((a j).shown 0 n).law g,← (hd j).law (fun w => g ((o j).atBox n w))]
  exact MeasureTheory.integral_congr_ae (.of_forall fun ω => congrArg g (hj ω))

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
