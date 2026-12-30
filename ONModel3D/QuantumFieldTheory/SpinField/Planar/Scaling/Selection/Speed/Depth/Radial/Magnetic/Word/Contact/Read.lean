module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope

/-! Generate the uncorrected magnetic comparison at any common
displacement. The same finite-depth layer gives the stationary test
and the zeroth order measured record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Asymptotics Filter Module Reference Meet Residue
open Meet.Detection Meet.Posterior Meet.Resolvent Meet.Trajectory
open Letter (Experiment)
open Selection.Path (origin)
open Selection.Path.Move (Agree values Adjacent)
open Selection.Layer (displacement restartDisplacement Comparison)
open Selection.Layer.Word (Limits Approach)
open scoped Topology
open Meet.Weight (Decay threshold actual Room)
open UniqueCFT.Rigidity.Arc (scalar)

variable {ι A X : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Meet.Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {w J : ℕ → ℝ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {D : Detector A X} {L : Selection.Layer.Word.Transform V (E →L[ℝ] ℝ)}
    {H : FormalMultilinearSeries ℝ V V} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Meet.Reading.Sample B (z s i)}
    {Λ : Meet.Reading.Exhaustion} {m k : ℕ} {K : Channel k A}
    {b : Basis ι ℝ X} {P : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {H₀ : Type*} [NormedAddCommGroup H₀] {f : X → H₀}
    {sensor : X → Reader A} {src : X → Source} {Y : X → Reference.Table A}
    {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ}
    {a₁ a₂ b₁ b₂ : ℝ} {Δ β C E₁ : ℝ}
    {c : κ → Network.Eliminate.Label a₁ a₂ →₀ ℝ}
    {d : κ → Network.Eliminate.Label b₁ b₂ →₀ ℝ}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {R : ℕ → F.Tone → ℝ} {G : Arm.Rate} {z₀ : ℕ → Network.Table.Map F.Tone}
    {Z : (ι → ℝ) → Network.Table.Map F.Tone} {T : F.Tone → MvPowerSeries ι ℂ}

theorem Reports.read {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Network.Table.Map F.Tone)}
    {y : ℕ → X} {target : ℕ → Network.Table.Map F.Tone}
    (h : Reports l y (scale y w m) F Δ β c d p target)
    (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hm : 0 < m) (hy : Tendsto y l (𝓝 0))
    (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    (hβ : 0 < β) (hcost : G.C * (G.T+G.T) ≤ F.cost)
    (hprice : G.r ≤ Network.Flow.markPrice F.ratio.val)
    (hstage : Arm.Stage l F (Weight.threshold w J) (Weight.actual w J) p R G C E₁)
    (hz : Layer.Records l F β (Weight.threshold w J) R z₀)
    (hv : Layer.Matches l (Layer.chart F) (Weight.threshold w J) (Weight.actual w J)
      (Layer.weigh F β (Arm.layers p)) v C)
    (ht : Decay l (Layer.chart F) target) :
    Agree l (scale y w m) (values (Magnetic.raw (Layer.chart F) z₀
      (Weight.threshold w J) (Weight.actual w J) v) (fun _ => y)) (fun _ => target) := by
  have hs : Small l y w := ⟨hy,hw.zero,hw.pos.mono fun _ hi => hi.le⟩
  exact h.agree (hs.positive hw.pos hm)
    (hs.nonneg.mono fun _ hi => le_add_of_nonneg_right (pow_nonneg hi _))
    (Weight.room hs hw.pos hm hJ hj) hA hB hβ hcost hprice hstage hv hz ht

omit [Fintype κ] in
theorem record [l.NeBot] {U : ι → MvPowerSeries ι ℂ}
    (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hA : 1 < F.protect) (hB : F.protect^2 < F.ratio.val)
    (hβ : 0 < β) (hcost : G.C * (G.T+G.T) ≤ F.cost)
    (hprice : G.r ≤ Network.Flow.markPrice F.ratio.val)
    (hstage : Arm.Stage l F (Weight.threshold w J) (Weight.actual w J) p R G C E₁)
    (hz : Layer.Records l F β (Weight.threshold w J) R z₀)
    (hZ : AnalyticAt ℝ Z 0) (hI : ∀ t, T t - scalar (fun y => Z y t) ∈ forceIdeal U)
    (hfinite : ∀ j D, (Set.range fun t : Signal.Part F D => fun s => p s j t.val).Finite)
    (hcompare : Profile.Compares l F β b U p T) :
    ∃ v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Network.Table.Map F.Tone),
      let q := Magnetic.raw (Layer.chart F) z₀ (Weight.threshold w J) (Weight.actual w J) v
      Layer.Matches l (Layer.chart F) (Weight.threshold w J) (Weight.actual w J)
        (Layer.weigh F β (Arm.layers p)) v C ∧
        (∀ n, origin (q n) = z₀ n) ∧ BoundedCoeff l q ∧
        Fixed.Stationary l b U (Z ∘ b.equivFunL) q := by
  have h := room hw hJ hj
  obtain ⟨v,hv,he⟩ := hstage.certified hA hB h hβ hcost hprice hz
  exact ⟨v,hv,origin_raw _ _ _ _ _,(he.estimate hw h).bounded,
    Profile.stationary hZ hI hfinite hstage.initial (G.factor.trans hcost)
      hβ.le hw h hv he.level hcompare⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
