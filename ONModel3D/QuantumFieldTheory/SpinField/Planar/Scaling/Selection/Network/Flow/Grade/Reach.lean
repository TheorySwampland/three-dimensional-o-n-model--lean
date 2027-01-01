module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Along

/-! Read every strong template on the physical stationary arc using the same ordinary chart and the actual analytic inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "β" => (width m:ℝ)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M
local notation "J" => Letter.Period.Separated.Quotient a.drift M

open Critical.Interaction (Kernel)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data)

variable {T : Type} [Fintype T] {H : Frame T} {q : H.Tables} (b : Mark.Book T)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (T → (MvPowerSeries (Fin r) ℝ))} {Y : Family → (MvPowerSeries (Fin r) ℝ)}
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {t : Gain H q} {θ : Wide}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {k : I → Kernel 2}
    {δ : I → ℝ} {P : I → FieldLaw 2}

theorem bound (hu : IsUnit (matrixAt H y.lifted 0)) :
    ∃ A : ℝ, ∀ᶠ z in 𝓝 0, ∀ i j, |Mark.Book.entry (dualAt H y.lifted z) i j| ≤ A := by
  let c (z : (Fin r → ℝ)) := fun p : T × T => Mark.Book.entry (dualAt H y.lifted z) p.1 p.2
  have hc : ContinuousAt c 0 :=
    continuousAt_pi.mpr fun p => ((y.physical.dual hu).2 p.1 p.2).continuousAt
  refine ⟨‖c 0‖ + 1,?_⟩
  filter_upwards [hc.norm.tendsto.eventually_lt_const (lt_add_one _)] with z hz i j
  change |c z (i,j)| ≤ _
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (c z) (i,j)).trans hz.le

theorem along (hu : IsUnit (matrixAt H y.lifted 0))
    (hd : ∀ v, Mark.gram H u.form (D v) = v) (hp : b.Printed u.form D H Y)
    (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (ht : t.Extends a.drift Y θ) (hf : Fit H)
    (hz : Tendsto z l (𝓝 0)) (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0)
    (ha : ∀ᶠ i in l, Data (P i) (k i) (δ i))
    (hr : ∀ᶠ i in l, y.Reads (z i) (k i) (δ i)) :
    Along t b θ l k δ := by
  obtain ⟨x,hx,h₀,hm⟩ := y.physical.printed t hu hd hp hi hg a.experiment.zero ht hf
  obtain ⟨A,hA⟩ := y.bound hu
  refine ⟨x ∘ z,?_,dualAt H y.lifted ∘ z,A,?_⟩
  · rw [← h₀]
    exact hx.continuousAt.tendsto.comp hz
  filter_upwards [hs,ha,hr,hz.eventually hm,hz.eventually hA] with i hs' ha' hr' hm' hA'
  have he := hr'.law_eq ha'.conformal
  have hp' := hm' hs' (by rw [he]; exact law_similar ha'.conformal)
    (by rw [he]; exact hr'.empty)
  rw [he] at hp'
  exact ⟨hp'.1,hA',hp'.2⟩

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
