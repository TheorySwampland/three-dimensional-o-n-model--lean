module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Words

/-! Produce the contact and both measured base terms for the
uncorrected renewal. The full magnetic record and the displacement use
the same visited posterior solution and detector chart. -/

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
open Cut (unitCoeff)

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
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Network.Flow.Frame κ}
    {a₁ a₂ : ℝ} {Δ β γ C : ℝ} {τ : Critical.Spacing}
    {c : κ → Network.Eliminate.Label a₁ a₂ →₀ ℝ}
    {d : κ → Network.Eliminate.Sample.Exterior →₀ ℝ}
    {R : ℕ → F.Tone → ℝ} {G : Arm.Rate} {z₀ : ℕ → Network.Table.Map F.Tone}
    {Z W : (ι → ℝ) → Network.Table.Map F.Tone} {T : F.Tone → MvPowerSeries ι ℂ}
    {p : ℕ → ℕ → List Signal.Mark → X → WordJet.Direction}

set_option maxHeartbeats 600000 in
theorem measured [l.NeBot] (Φ : Reference.Family K D f sensor src Y)
    {Q : Meet.Reading.Sample B (Φ.letter 0)}
    (ht : Approach l (Weight.actual w J) t Z₀ H L Q u₀)
    (hs : Compare.Response l (Weight.actual w J) t B.mass (B.cylinders.operator D) r)
    (hp : Limits l b (B.cylinders.words t r) P)
    (hK : Selection.Layer.Word.Common b K D (Φ.letter 0) P) (hl : l ≤ atTop)
    (hq : Tendsto (fun s => D.read (z s 0)) l (𝓝 (D.read (Φ.letter 0))))
    (hm : 2 ≤ m) (hw : PositiveScale l w) (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hd : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (z (s+1) 0) - D.read (z s 1)) =O[l] fun s => w s^N)
    (hrestart : Comparison l (scale (restartDisplacement D z) w m) Z₀ Λ t (fun s => z (s+1)))
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hβ : 0 < β) (hcost : G.C * (G.T+G.T) ≤ F.cost)
    (hprice : G.r ≤ Network.Flow.markPrice F.ratio.val)
    (hz : Layer.Records l F β (Weight.threshold w J) R z₀)
    (hZ : AnalyticAt ℝ Z 0) (hγ : γ < β) (hW : ContinuousAt W 0)
    (he : ∀ᶠ x in 𝓝 0, Z x = F.widen γ β (W x))
    (hI : ∀ t, T t - scalar (fun y => Z y t) ∈ forceIdeal (Experiment.drift K b D (P 0)))
    (ha : Factors l F Δ (unitCoeff τ Δ c) (unitCoeff τ Δ d) (Weight.threshold w J)
      (Weight.actual w J) (Short.slot τ Δ c d p) R G C)
    (hcompare : Profile.Compares l F β b (Experiment.drift K b D (P 0)) (Short.read τ Δ c d p) T)
    (hnext : Decay l (Layer.chart F) (fun s => z₀ (s+1)))
    (hn : let y := restartDisplacement D z
      Reports l y (scale y w m) F Δ β (unitCoeff τ Δ c) (unitCoeff τ Δ d)
        (Short.read τ Δ c d p) (fun s => z₀ (s+1)))
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ᶠ s in l, f (x s) = 0) →
      let y := fun s => D.read (Φ.letter (x s)) - D.read (z s 0)
      let a := scale y w m
      Comparison l a Z₀ Λ t (fun s _ => Φ.letter (x s)) ∧
      Reports l y a F Δ β (unitCoeff τ Δ c) (unitCoeff τ Δ d)
        (Short.read τ Δ c d p) ((Z ∘ b.equivFunL) ∘ x)) :
    ∃ v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Network.Table.Map F.Tone),
      let q := Magnetic.raw (Layer.chart F) z₀ (Weight.threshold w J) (Weight.actual w J) v
      let u := t.drift (B.cylinders.operator D) r
      Layer.Matches l (Layer.chart F) (Weight.threshold w J) (Weight.actual w J)
        (Layer.weigh F β (Arm.layers (Short.read τ Δ c d p))) v C ∧
      (∀ n, origin (q n) = z₀ n) ∧ BoundedCoeff l u ∧ (∀ n, origin (u n) = displacement D z n) ∧
      Observations l b (Experiment.drift K b D (P 0)) w f (Z ∘ b.equivFunL) D.read K.push q u ∧
      Adjacent l w (displacement D z) q ∧ Adjacent l w (displacement D z) u := by
  have hA' := one_lt_two.trans_le hA
  obtain ⟨E,hstage⟩ := ha.stage hA' hB
  obtain ⟨v,hv,hv₀,hb,hf⟩ := record hw hJ hj hA' hB hβ hcost hprice hstage hz hZ hI
    (Short.finite_read τ Δ c d hA hB p) hcompare
  have hm' : 0 < m := by omega
  refine ⟨v,hv,hv₀,motion Φ ht hs hp hK hl hq hm hw hJ hj hd hr hrestart ?_ hb hf ?_⟩
  · intro x ht' hx'
    obtain ⟨hc,hR⟩ := hx x ht' hx'
    have hy := (Φ.small ht' hx' hq hw.zero (hw.pos.mono fun _ h => h.le)).displacement
    have hu := (b.equivFunL.continuous.tendsto _).comp ht'
    rw [map_zero] at hu
    exact ⟨hc,hR.read hw hJ hj hm' hy hA' hB hβ hcost hprice hstage hz hv
      (wider (x := b.equivFunL ∘ x) hγ hW he hu)⟩
  have hd' (N : ℕ) : (fun s => restartDisplacement D z s - displacement D z s) =O[l]
      fun s => w s^N := by
    refine (hr N).congr_left fun s => ?_
    rw [restartDisplacement,displacement,sub_sub_sub_cancel_right]
  have hy := (Path.Move.restart_bound hd hd').trans_tendsto hw.zero
  simp only [hv₀]
  exact hn.read hw hJ hj hm' hy hA' hB hβ hcost hprice hstage hz hv hnext

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
