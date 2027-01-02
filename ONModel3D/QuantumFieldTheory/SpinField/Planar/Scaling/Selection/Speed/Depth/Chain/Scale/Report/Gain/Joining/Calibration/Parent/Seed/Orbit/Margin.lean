module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Condition
import Mathlib.Tactic.Linarith

/-! Fund both supports with the same actual bulk radius, the same marked source and the same directional velocities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


open Start.Transfer.RealArc (Rates)
open Start.Seam (Full)
open Precision.Seed.Bare.Rooted (paired_widths funded_insertion)

open Shield.Spectator

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]


theorem tight_size {κ : Type} {F : Frame κ} {R U v b : ℝ}
    (hp : 1 ≤ F.protect) (hb : Start.Transfer.Bulk.Size F U R b)
    (hv : U+v < R) :
    ∃ c, Start.Transfer.Bulk.Size F U R c ∧ F.protect*c ≤ (R-U-v)/4 := by
  have h₀ : 0 < F.protect := one_pos.trans_le hp
  have h₁ : 0 < (R-U-v)/4 := by linarith only [hv]
  let c := min b ((R-U-v)/4/F.protect)
  have hcb : c ≤ b := min_le_left _ _
  refine ⟨c,⟨hb.spacing,lt_min hb.positive (div_pos h₁ h₀),hcb.trans hb.small,?_⟩,?_⟩
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcb h₀.le)).trans_lt hb.room
  rw [mul_comm]
  exact (le_div_iff₀ h₀).mp (min_le_right _ _)

set_option maxHeartbeats 2400000 in
theorem margined (hsp : t.spacious) (hcost : t.gain.a * t.frame.cost ≤ X.F.cost)
    (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {x : B → Table.Map t.frame.Tone} {b : B → B →L[ℝ] (Fin r → ℝ)}
    (h₀ : x 0 = t.frame.slice t.gain.sheet μ.width) (hx : AnalyticAt ℝ x 0)
    (hb : AnalyticAt ℝ b 0)
    (direction : V → B) (hd : ∀ i, ‖direction i‖ ≤ 1) {R H δ : ℝ} {m a : ℕ}
    (g : Cluster.Scheme X.F u R H δ m a)
    {u₁ v₁ : ℝ} (hu : R/2 < u₁) (hu' : u₁ ≤ R*(1/2+δ)) (hv : u₁+v₁ < R) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let N := {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum}
    let U := R*(1/2+δ)
    let E := fun i => (paired_widths t J hw hθ (Shield.Spectator.Family.along_zero h₀ (direction i))
      (Shield.Spectator.Family.along_analytic hx (direction i))).1
    let v := fun i => fun z : ℝ => b (z • direction i) (direction i)
    ∃ (K b₀ : ℝ) (hK : 0 ≤ K), Room.Ample X₀.F N K ∧ X₀.F.protect*b₀ ≤ (R-u₁-v₁)/4 ∧
      Start.Contact.Setup X₀.F N u₁ ∧ Start.Transfer.Bulk.Size X₀.F u₁ R b₀ ∧
      Start.Contact.Setup X₀.F N U ∧ Start.Transfer.Bulk.Size X₀.F U R b₀ ∧
      ∃ (C₁ C : Rates) (M₁ M : ℝ), ∀ i,
        Nonempty (Full (E i) t.result.solution hK t.gain.one (v i) u₁ R C₁ M₁ 0) ∧
        Nonempty (Full (E i) t.result.solution hK t.gain.one (v i) U R C M 0) := by
  intro X₀ N U E v
  have hu₂ : U ≤ 1 := g.room.trans (by linarith only [g.small])
  have hA : Room.Ample t.frame N t.frame.bound := hsp.ample
  obtain ⟨K,b',hK,h,hS₁,hB'⟩ := Start.Seam.setup J.period J.long J.protect J.ends hA
    X.valid.fit (t.placement (1/3) le_rfl) g.geometry.step hu (hu'.trans hu₂)
  obtain ⟨b₀,hB₁,hp⟩ := tight_size g.protect hB' hv
  have hS : Start.Contact.Setup X₀.F N U := ⟨hS₁.ample,hS₁.fit,hS₁.templates,hu₂⟩
  have hB : Start.Transfer.Bulk.Size X₀.F U R b₀ :=
    ⟨hB₁.spacing,hB₁.positive,hB₁.small,hB₁.room.trans_le hu'⟩
  have hfull {u₂ : ℝ} (hs : Start.Contact.Setup X₀.F N u₂)
      (h₂ : Start.Transfer.Bulk.Size X₀.F u₂ R b₀) :=
    Shield.Spectator.Family.funded_full t.result.solution h hs hK h₂
      t.gain J.move (fun i => (paired_widths t J hw hθ (Shield.Spectator.Family.along_zero h₀ i)
        (Shield.Spectator.Family.along_analytic hx i)).1) t.result.valid.fit hcost J.protect
      h₀ hx hb hd
  obtain ⟨C₁,M₁,h₁⟩ := hfull hS₁ hB₁
  obtain ⟨C,M,h₂⟩ := hfull hS hB
  exact ⟨K,b₀,hK,h,hp,hS₁,hB₁,hS,hB,C₁,C,M₁,M,fun i => ⟨h₁ i,h₂ i⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
