module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Visit

/-! Use one visited response for all four uncorrected renewal
fields. The series matches the printed family through the same
physical conditional experiment that supplies the two base changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Asymptotics Filter Module Reference Meet Residue
open Meet.Detection Meet.Posterior Meet.Resolvent Meet.Trajectory
open Letter (Experiment)
open Selection.Path (origin)
open Selection.Path.Move (Adjacent)
open Selection.Layer (displacement restartDisplacement Comparison)
open Selection.Layer.Word (Limits Approach)
open scoped Topology
open UniqueCFT.Rigidity.Arc (scalar complexSeries)
open Critical Letter.Packet.Field
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Network.Flow.Mark (Book gram)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Cap.Physical (Modes)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Arm (Rate)

variable {A : Type} [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Low.Setup v r} [FiniteDimensional ℝ (Modes v)]
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0)
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Network.Flow.Frame κ}
    {c : Book κ} {α ε β γ C : ℝ} {g : ℕ} {G : Rate}
    {R : ℕ → F.Tone → ℝ} {z₀ : ℕ → Network.Table.Map F.Tone}
    {Z W : (Fin r → ℝ) → Network.Table.Map F.Tone}
    {T : Network.Flow.Family → MvPowerSeries (Fin r) ℝ}
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Meet.Reading.Tests (A × Tag.Bits) E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l l₀ : Filter ℕ} {w J : ℕ → ℝ}
    {Y₀ : ℕ → FormalMultilinearSeries ℝ (Modes v) (Sequence (V × (E →L[ℝ] ℝ)))}
    {L : Selection.Layer.Word.Transform V (E →L[ℝ] ℝ)}
    {H : FormalMultilinearSeries ℝ V V} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters (A × Tag.Bits)} {Z₀ : ∀ s i, Meet.Reading.Sample B (z s i)}
    {Λ : Meet.Reading.Exhaustion}
    {P : ℤ → Letter.Pattern (A × Tag.Bits) → MvPowerSeries (Fin r) ℝ}
    {H₀ : Type*} [NormedAddCommGroup H₀] {f : Modes v → H₀}
    {sensor : Modes v → Reader (A × Tag.Bits)} {src : Modes v → Source}
    {Y : Modes v → Reference.Table (A × Tag.Bits)}

local notation "b" => OrthonormalBasis.toBasis (Low.Setup.orthonormalBasis s)
local notation "D" => StationaryCoordinates.detector a
local notation "p" => Profile.sample (Survey.sample v g 4) (Meet.Detection.Cylinders.words
  (Meet.Reading.Tests.cylinders B) t Y₀)
local notation "J₀" => MvPowerSeries (Fin r) ℝ

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
theorem joint [l.NeBot] (Φ : Reference.Family v.K D f sensor src Y)
    {Q₀ : Meet.Reading.Sample B (Φ.letter 0)}
    (ht : Approach l (Weight.actual w J) t Z₀ H L Q₀ u₀)
    (hs : Compare.Response l (Weight.actual w J) t B.mass (B.cylinders.operator D) Y₀)
    (hlim : Limits l b (B.cylinders.words t Y₀) P)
    (hK : Selection.Layer.Word.Common b v.K D (Φ.letter 0) P)
    (h₀ : P 0 = Seed.source a)
    (hstep : ∀ j x, P (j+1) x = MvPowerSeries.subst (Letter.step a.drift) (P j x))
    (hl : l ≤ atTop) (hl₀ : l ≤ l₀)
    (hq : Tendsto (fun s => (D).read (z s 0)) l (𝓝 ((D).read (Φ.letter 0))))
    (hm : 2 ≤ q) (hw : PositiveScale l₀ w) (hJ : Depth.Common l₀ w J)
    (hd : displacement D z =O[l] w)
    (hr : ∀ N : ℕ, (fun s => (D).read (z (s+1) 0) - (D).read (z s 1)) =O[l] fun s => w s^N)
    (hrestart : Comparison l (scale (restartDisplacement D z) w q) Z₀ Λ t (fun s => z (s+1)))
    (hv : Survey.Verified v) (hg : 0 < g) (hε : 8 ≤ (g:ℝ)*ε)
    (u : Fields a α) (hu : u.seed = Seed.physical v h hp) (hα : Δ < α)
    (hF : F.period = (width m:ℝ)) (hτ : c.unit.val ≤ 1)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hmargin : Geometry.Margin ε c.inner c.outer) (hends : F.ends = c.ends)
    {V₀ : Module.End J₀ (κ → J₀)} (hV : ∀ y, gram F u.form (V₀ y) = y)
    (hT : c.Printed u.form V₀ F T)
    (hβ : 0 < β) (hcost : G.C * (G.T+G.T) ≤ F.cost)
    (hprice : G.r ≤ Network.Flow.markPrice F.ratio.val)
    (hz : Layer.Records l₀ F β (Weight.threshold w J) R z₀)
    (hbound : ∀ᶠ i in l₀, ∀ t, F.size t ≤ Weight.threshold w J i → |R i t| ≤ Layer.load F 0 t)
    (hZ : AnalyticAt ℝ Z 0) (hγ : γ < β) (hW : ContinuousAt W 0)
    (he : ∀ᶠ x in 𝓝 0, Z x = F.widen γ β (W x))
    (hI : ∀ t, complexSeries _ (scaled F T β t) - scalar (fun y => Z y t) ∈
      forceIdeal (fun i => complexSeries _ (a.drift i)))
    (ha : Factors l F c.base c.inner c.outer (Weight.threshold w J)
      (Weight.actual w J) (Short.slot c.unit c.base c.left c.right p) R G C)
    (hn : let y := restartDisplacement D z
      Reports l y (scale y w q) F c.base β c.inner c.outer
        (Short.read c.unit c.base c.left c.right p) (fun s => z₀ (s+1)))
    (hx : ∀ x : ℕ → Modes v, Tendsto x l (𝓝 0) → (∀ᶠ s in l, f (x s) = 0) →
      let y := fun s => (D).read (Φ.letter (x s)) - (D).read (z s 0)
      let j := scale y w q
      Comparison l j Z₀ Λ t (fun s _ => Φ.letter (x s)) ∧
      Reports l y j F c.base β c.inner c.outer
        (Short.read c.unit c.base c.left c.right p) ((Z ∘ (b).equivFunL) ∘ x)) :
    ∃ v₀ : ℕ → ℕ → FormalMultilinearSeries ℝ (Modes v) (Network.Table.Map F.Tone),
      let raw := Magnetic.raw (Layer.chart F) z₀ (Weight.threshold w J) (Weight.actual w J) v₀
      let shift := t.drift (B.cylinders.operator D) Y₀
      Layer.Matches l (Layer.chart F) (Weight.threshold w J) (Weight.actual w J)
        (Layer.weigh F β (Arm.layers (Short.read c.unit c.base c.left c.right p))) v₀ C ∧
      (∀ n, origin (raw n) = z₀ n) ∧ BoundedCoeff l shift ∧
      (∀ n, origin (shift n) = displacement D z n) ∧
      Observations l b (fun i => complexSeries _ (a.drift i)) w f (Z ∘ (b).equivFunL)
        (D).read v.K.push raw shift ∧
      Adjacent l w (displacement D z) raw ∧ Adjacent l w (displacement D z) shift := by
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl₀,hw.zero.mono_left hl₀⟩
  have hE := hJ.nonneg.filter_mono hl₀
  have hej := hJ.room.mono hl₀
  have hnext := next_decay hw hJ hl₀ hz hβ hbound
  have hz' : Layer.Records l F β (Weight.threshold w J) R z₀ :=
    ⟨hz.active.filter_mono hl₀,hz.zero.filter_mono hl₀⟩
  have hh : Experiment.drift v.K b D (P 0) = fun i => complexSeries _ (a.drift i) := by
    rw [h₀]
    rfl
  have ht' := Survey.agrees h hp hv hg hε u hu hα hF hτ hA hB hmargin hends hV hT
    hlim h₀ hstep hw' hE hej ha (β := β)
  rw [← hh] at hI ht' ⊢
  exact measured Φ ht hs hlim hK hl hq hm hw' hE hej hd hr hrestart hA hB hβ
    hcost hprice hz' hZ hγ hW he hI ha ht' hnext hn hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
