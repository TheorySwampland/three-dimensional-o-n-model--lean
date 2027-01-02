module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Applied.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Applied.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Next
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Factors

/-! Apply both measured reports to the two actual records of the late template and keep the sensor comparison on the full interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling

open Critical Filter Network Real Stress
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open NonGaussian Chain.Scale.Cap.Physical
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

attribute [local instance] Template.book_finite

variable {Q : FieldLaw 2} {Δ A₀ : ℝ} {R₀ : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r₀ j : ℕ}
    {sp : Flow.Spectrum Q Δ} {E : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {y : OrthonormalBasis (Fin r₀) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c : κ → Label (R₀.val/32) (R₀.val/16) →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {β M C₀ δ₀ : ℝ} {w J J' : ℕ → ℝ}
    {Γ : ℝ → ℝ}

open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Letter.Packet.Field (Model)
open Chain.Scale.Report (layers)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] [DecidableEq κ]
    {q r m L G N : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ τ₀ freq t η α : ℝ} {g : ↥(box N) → RealTest}
    {hS : IsRawField S} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}
    {ρ : Group3 →* Equiv.Perm A} {a₀ : Spacing} {v : Model Q Δ m (A × Tag.Bits)}
    (T : Template sp E u y R₀ A₀ (width m) j c d₀)
    {ρ₁ : Spacing} {a : Arm.Rate} {D₁ : ℝ}

open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Actual.Bridge (Calibration)
open Network.Flow (Wide)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open UniqueCFT.Rigidity.Arc (scalar complexSeries)
open Selection.Layer (displacement)
open scoped Topology Chain.Scale.Nearby
open Network.Flow.Mark (gram)
open Asymptotics
open Contact (stationaryPoint marks)
open Radial.Magnetic.Word.Geometry (Ready)

variable [FiniteDimensional ℝ (Modes v)]
    {s : Stationary v} {n : ℕ} {δ₁ κ₀ : ℝ} {hκ : 0 < κ₀}
    {route : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f₁ : ℕ → Actual.Update.Layers (A × Tag.Bits)}
    {C : Calibration hν ε δ₁ (calibrationLevel hν) s (Chain.axis ν S p Q m L) w
      (Chain.Lookup.letters hν S h ψ freq g m ((width m:ℝ)^Δ) t D L) hκ route f₁}
    {H : Type} [NormedAddCommGroup H]
    {φ : Modes v → H} {sensor : Modes v → Reference.Reader (A × Tag.Bits)}
    {src : Modes v → Reference.Source}
    {c₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {Y₀ : (Fin s.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {Φ : Reference.Family v.K s.coordinates.detector φ sensor src
      (Trace.table s.setup.orthonormalBasis.toBasis c₀ Y₀)}
    {htab : Trace.TableData s.coordinates.drift (MvPowerSeries.subst s.coordinates.inverse ∘
      Letter.Center.Test.words v.estimates s.setup.dynamics.Q) c₀ Y₀}
    (A₁ : C.Reading J n Φ htab)
    {k : Modes v → Critical.Interaction.Kernel 2} {δ₂ : Modes v → ℝ}
    {z₀ : ℕ → Table.Map T.frame.Tone}
    {W : (Fin s.rank → ℝ) → Table.Map T.frame.Tone}
    {Z₁ : Flow.Family → MvPowerSeries (Fin s.rank) ℝ}
    {σ : ℝ} {a₁ : ℕ} (ω : CutWidths a₁ σ)

local notation "z" => ((width m:ℝ)^Δ)
local notation "P" => Chain.accepted ν g m z t L
local notation "U" => Chain.Lookup.letters hν S h ψ freq g m z t D L
local notation "Y" => fun k => Survey.shell m G (Survey.thickness 4 k)
local notation "l" => Chain.axis ν S p Q m L
local notation "clock" => time (log (width L)) (log (width m))
local notation "N₀" => Meet.Weight.actual w J'
local notation "J₀" => Meet.Weight.threshold w J'
local notation "M₀" => fun n => Contact.reading hν T.book E R₀ (width m ^ j) T.frame (clock n)
local notation "Z" => Profile.sample (Survey.sample v G 4) (C.words J A₁.R)
local notation "graph" => Short.read T.book.unit T.book.base T.book.left T.book.right Z
local notation "det" => s.coordinates.detector
local notation "b" => s.setup.orthonormalBasis.toBasis
local notation "X" => Modes v
local notation "f₀" => (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i))
local notation "x₀" => displacement det (layers U)
local notation "shift" => Meet.Posterior.Base.drift (C.base J)
  (Meet.Detection.Cylinders.operator (Meet.Reading.Tests.cylinders (Actual.Test.tests (A × Tag.Bits))) det) A₁.R
local notation "view" => Coupling.Observed l w J' T.frame

set_option maxHeartbeats 4000000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

theorem panel [(Chain.axis ν S p Q m L).NeBot]
    (hn : C.Nested J J') (hm : 1 ≤ m)
    (hr : Chain.Lookup.Rule hν hS h hψ freq τ (min τ₀ (δ/2)) g m z t D)
    (hwit : Chain.Lookup.Witness hν S p a₀ h ψ freq τ₀ g t D ρ v)
    (hp₀ : 0 < entry v.system v.W 0 0) (hρ : Adapted f R ρ) (hi : Invariant ψ)
    (hf : Magnet.Correct ν ψ e freq (min τ₀ (δ/2))) (hP : ∀ᶠ n in l, P n)
    (hp : p ≠ 0) (hmeas : Equator.Rigid.Measured ν S p)
    (hε : Tolerances hν hS hp hmeas ε δ₁)
    (hβ : 0 < β) (hΓ : Envelope Γ (log (width m)))
    (hv : ∀ i, Bound Γ β (measurement ν S p i ∘ spacing))
    (hwall : Wall hν S p sp R₀ E c d₀ A₀ M C₀ δ₀ (width m ^ j)) (hspan : 2 ≤ R₀.val*A₀)
    (hsρ : 64*ρ₁.val ≤ α) (hh : TreeJet.HeightBound hν ρ₁ D₁)
    (hset : TreeJet.Setting ν T.book D₁ M C₀ (((width m^j:ℕ):ℝ)^(-(3+6*δ₀))) a)
    (hgeom : ∀ b₀ ≥ 1, TreeJet.Adjust.Geometry T.frame T.book m G b₀ (width m^j) R₀ ρ₁ α)
    (hG : 16 ≤ (G:ℝ)*α)
    (hcost : a.C * (a.T+a.T) ≤ T.frame.cost) (hprice : a.r ≤ Flow.markPrice T.frame.ratio.val)
    (hnext : (fun i => w (i+1)) =O[l] w) (hver : Survey.Verified v)
    (u₁ : Fields s.coordinates (Δ+2*σ)) (hu : u₁.seed = Seed.physical v hwit.action hp₀)
    (hσ : 0 < σ)
    {B : Module.End (MvPowerSeries (Fin s.rank) ℝ) (κ → MvPowerSeries (Fin s.rank) ℝ)}
    (hB : ∀ y, gram T.frame u₁.form (B y) = y) (hY : T.book.Printed u₁.form B T.frame Z₁)
    (hW : AnalyticAt ℝ W 0) (hW₀ : W 0 = T.frame.slice (Flow.Slot.table T.result) ω.inner.width)
    (hI : ∀ t, complexSeries _ (scaled T.frame Z₁ ω.inner.val t) -
      scalar (fun y => W y t) ∈ forceIdeal f₀)
    (hrec : Recorded hν S p R₀ E c d₀ A₀ (width m^j) T.frame
      (log (width L)) (log (width m)) w J' ω.outer.val z₀)
    (hrecords : ∀ x ≥ (0:ℝ), ∃ z', Recorded hν S p R₀ E c d₀ A₀ (width m^j) T.frame
      (log (width L)) (log (width m)) w J' x z')
    (hfixed : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) →
      Magnetic.Word.Trace.Target l (Meet.Weight.actual w J) v.K (fun i _ => Φ.letter (x i)))
    (hrestore : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) →
      ∃ C ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ L ≥ (0:ℝ), ∃ c₁ > (0:ℝ),
        ∀ᶠ i in l, ∀ t : T.frame.Tone, T.frame.size t ≤ J₀ i →
          ∀ j ∈ Finset.Icc (Meet.Weight.start C (T.frame.size t)) (N₀ i), ∀ w', Ready α t j w' →
            let V' := Survey.panel v.K (Y j) (Seed.mark v) (marks T.book t j w')
            let Q' := Meet.Mixing.mean (Φ.letter (x i)) V'.sites
            V'.Positive Q' ∧ V'.Priced Q' (stationaryPoint (k (x i)) (δ₂ (x i)) T.book t w') j B L c₁ (Real.exp (B * T.frame.size t)))
    (hpoint : ∀ x : ℕ → X, Tendsto x l (𝓝 0) → (∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) →
      ∀ᶠ i in l, ∀ β ≥ ω.inner.val, ∀ t : T.frame.Tone, ∃ u : Contact.Realization T.book t,
        u.point = stationaryPoint (k (x i)) (δ₂ (x i)) T.book t ∧
        T.frame.widen ω.inner.val β (W ((b).equivFunL (x i))) t = (Magnetic.Word.Layer.load T.frame β t)⁻¹ * u.value) :
    Exchange.Sensors ν ψ e freq (min τ₀ (δ/2)) v.interior v.U.letter (layers U) l
      (Meet.Weight.actual w J) ∧
    ∃ ω' : Wide, ω.inner.val < ω'.val ∧ ω'.val < ω.outer.val ∧
    ∃ z' : ℕ → Table.Map T.frame.Tone, ∃ K ≥ (1:ℝ), ∃ outer : view ω.outer M₀ z₀ graph K b f₀ φ
        (T.frame.widen ω.inner.val ω.outer.val ∘ W ∘ (b).equivFunL) (det).read v.K.push x₀ shift,
    ∃ inner : view ω' M₀ z' graph K b f₀ φ
        (T.frame.widen ω.inner.val ω'.val ∘ W ∘ (b).equivFunL) (det).read v.K.push x₀ shift,
      Fold.Stronger l w x₀ (T.frame.widen ω'.val ω.outer.val) (T.frame.slice (Flow.Slot.table T.result) ω'.width) (T.frame.slice (Flow.Slot.table T.result) ω.outer.width)
        outer.raw inner.raw ∧
      AnalyticAt ℝ (T.frame.widen ω.inner.val ω.outer.val ∘ W ∘ (b).equivFunL) 0 ∧
      (T.frame.widen ω.inner.val ω.outer.val ∘ W ∘ (b).equivFunL) 0 = T.frame.slice (Flow.Slot.table T.result) ω.outer.width ∧
      ∃ E, Arm.Stage l T.frame J₀ N₀ graph M₀ a K E := by
  have hguard := hwit.guarded hr hm C.axis.speed hn.wide.common C.order hP
  obtain ⟨hd,hsrc,htarget⟩ := A₁.observations hε.calibration hε.collar hguard hn
  obtain ⟨_,_,_,_,hg,_⟩ := id hf
  have hf' := Exchange.factors T hr hwit hp₀ hρ hi hf
    (Target.setup hν Current.bounded_twist).choose_spec.2 hε.target
    C.axis.speed hn.short hP hwall hspan hp hβ hΓ hv hg hsρ hh hset hgeom
    hε.aperture hε.ring hd
  refine ⟨Exchange.paired_sensors hr hwit hρ hi hm C.axis.speed hn.wide.common C.order hP,?_⟩
  obtain ⟨ω',h₁,h₂⟩ := between ω
  obtain ⟨z',hz'⟩ := hrecords ω'.val ω'.nonneg
  obtain ⟨hz,hbound⟩ := T.records hrec
  have hgeom₀ := hgeom 1 le_rfl
  have hA : 2 ≤ T.frame.protect := (by norm_num : (2:ℝ) ≤ 32).trans hgeom₀.protect
  have hB₀ := hgeom₀.large.trans_eq hgeom₀.ratio.symm
  have hg₀ : 0 < G := (by norm_num : 0 < (8:ℕ)).trans_le hgeom₀.index
  refine ⟨ω',h₁,h₂,z',?_⟩
  exact measured (g := G) (k := k) (e := δ₂) A₁ hwit.action hp₀ hn hm hnext hver hg₀ hG
    u₁ hu (lt_add_of_pos_right _ (by positivity)) T.period hgeom₀.short hA hB₀ hgeom₀.margin
    T.book_ends hB hY hcost hprice hbound hW hI T.result.solution.steady hW₀ h₁ h₂ hz
    (T.records hz').1 hg hf' hsrc htarget hfixed hrestore hpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling
end
