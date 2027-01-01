module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Panel

/-! For every depth jointly, the fixed outer sample has the same root marginal as the original first row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier Critical Filter
open UniqueCFT.Report (Law)
open Equator.Rigid (normalizedLaw)
open Translation.Placement (finer Decoder Outer Index)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Experiment (Pixels Profile)
open Experiment.Reading (regroup groupedReader Panel)
open scoped Classical Topology
attribute [local instance 2000] indexDecidable stopDecidable
variable {B U : Type} [Fintype B] [Fintype U] {m L : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {T : ℕ → Translation.Tilt (Word B m)} {S : ℕ → ℕ} {Δ δ D τ κ η : ℝ}
    {β : Group3 →* Equiv.Perm B} {W : Reader B}
    {o : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone}
    {u : Decoder Index B} {σ : SpinConfiguration 2}
    {h : ∀ n, (T n).Disk δ D} {ht : |τ| < δ}
    {p : ℕ × ℕ → Pixels B} {x : ∀ j : ℕ × ℕ, Profile ν ρ κ η j.2}
    {K : ℕ → Rules B m}

def Marginals (ρ : Tier.Route B (Word B m)) (K : ℕ → Rules B m)
    (o : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (S n) (T n).zone)
    (u : Decoder Index B) :=
  ∀ᶠ n in atTop, ∀ j : ℕ,
    let A := charts (T n) (S n) n
    Marginal A j ρ.kernel
      (entries ((regroup (finer Δ m (j+2) (o n) u) m).draw (normalizedLaw Q))
        (A.grow (j+1)).leaf)
      (fun z => mixed ρ.kernel (K n) j z.val)
      (entries (T n).base A.leaf) (fun z => topRule ρ.kernel (K n) z.val)

theorem marginals (a : Balance.Track B ρ J b G)
    (hp : Panel ν L β ρ κ η o u σ h ht Prod.snd p x) (K : ℕ → Rules B m) :
    Marginals ρ K o u := by
  filter_upwards [hp.inner,hp.full] with n hi hf
  intro j
  have hr := hi j
  have he : Pixels.rawSites m ((T n).zone ∪ box (S n)) j =
      ((charts (T n) (S n) n).grow (j+1)).leaf :=
    Pixels.leaves (L := charts (T n) (S n) 0) (R := charts (T n) (S n) n) rfl _
  rw [he] at hr
  exact common_marginal (fun l => p (n,l)) σ (h n) ht (S n) n id (K n) a tendsto_id hr hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
