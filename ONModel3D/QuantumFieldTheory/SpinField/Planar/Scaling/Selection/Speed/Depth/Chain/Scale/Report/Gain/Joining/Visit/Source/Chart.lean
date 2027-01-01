module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Geometry

/-! Select the survey from the given long chart and specialize every stationary word along the same real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Template

open Critical Network Filter Flow
open Eliminate (low Label realize)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (p : Template s e u y R A b j c d)

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty B] {m : ℕ} {v : Letter.Packet.Field.Model Q Δ m B}
    {s₀ : Setup v r}
    {a : StationaryCoordinates v.K s₀.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s₀.dynamics.Q) v.q s₀.dynamics.F}
    {α : ℝ} {w : Short.Free.Fields a α}

open Letter.Stationary (Generates)
open Letter.Period.Magnetic.Print (scaled)
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open Radial.Magnetic.Word.Contact (stationaryPoint)
open Flow.Mark (gram)
open Flow.Slot (table)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report.Gain.Joining.Spherical (Data)

variable {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {γ : Wide}
    {Z : (Fin r → ℝ) → Table.Map p.frame.Tone}

local notation "ι₀" => s₀.orthonormalBasis.toBasis.equivFunL

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem real_chart {M : ℝ} (h : Ready s e c d A M) (hb : b = width m)
    (hd : ∀ y, gram p.frame w.form (D y) = y) (hp : p.book.Printed w.form D p.frame Y)
    (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : AnalyticAt ℝ Z 0)
    (h₀ : Z 0 = p.frame.slice (table p.result) γ.width)
    (hm : ∀ t, complexSeries _ (scaled p.frame Y γ.val t) - scalar (fun z => Z z t) ∈
      forceIdeal (fun i => complexSeries (Fin r) (a.drift i))) :
    ∃ x : Grade.Survey w (table p.result) γ, x.x = Z ∧ x.book = p.book ∧ x.dual = D ∧
      ∀ P : Modes v → FieldLaw 2, (∀ᶠ z in 𝓝[{z : Modes v | (fun i => g i (ι₀ z)) = 0}] 0, Data (P z)
        (x.kernel (ι₀ z)) (x.exponent (ι₀ z))) →
      ∀ {l : Filter ℕ} (q : ℕ → Modes v), Tendsto q l (𝓝 0) → (∀ᶠ i in l, q i ∈ {z : Modes v | (fun i => g i (ι₀ z)) = 0}) →
        ∀ᶠ i in l, ∀ β ≥ γ.val, ∀ t, ∃ r : Radial.Magnetic.Word.Contact.Realization p.book t,
          r.point = stationaryPoint (x.kernel (ι₀ (q i))) (x.exponent (ι₀ (q i))) p.book t ∧
          p.frame.widen γ.val β (Z (ι₀ (q i))) t =
            (Radial.Magnetic.Word.Layer.load p.frame β t)⁻¹ * r.value := by
  have hperiod : width m = b^1 := by rw [hb,pow_one]
  have hjet (N : ℕ) (t : p.frame.Tone) := force_sample (Z := a.drift)
    (P := scaled p.frame Y γ.val t) (f := fun z => Z z t) a.experiment.zero (hm t) N
  obtain ⟨x,hx,he,hD⟩ := p.survey (D := D) (X := Y) (η := γ) (x := Z)
    w hp (l := 1) one_pos hperiod hz h₀ hjet
  refine ⟨x,hx,he,hD,?_⟩
  intro P hs l q hq hf
  have ht : Tendsto (ι₀ ∘ q) l (𝓝 0) := ((ι₀).continuous.tendsto' 0 0 (map_zero _)).comp hq
  have hl : Tendsto q l (𝓝[{z : Modes v | (fun i => g i (ι₀ z)) = 0}] 0) := tendsto_nhdsWithin_iff.mpr ⟨hq,hf⟩
  filter_upwards [ht.eventually (p.stationary_points (γ := γ) (Z := Z) x h hd hp hi hg hz hm),hf,
    hl.eventually hs] with i hr hv hu
  exact hr hv hu.conformal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Template
end
