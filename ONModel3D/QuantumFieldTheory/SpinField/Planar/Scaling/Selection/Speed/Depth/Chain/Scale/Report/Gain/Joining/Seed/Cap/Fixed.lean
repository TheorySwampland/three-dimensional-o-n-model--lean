module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Reflected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Insert
import Mathlib.Tactic.Positivity

/-! Transfer the weighted collar estimate to any spin observable
supported inside the recentered cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family (ℕ × ℕ) A ν m}

open Model
open Real (exp)

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ℕ} {v : Site} {R : ℕ}

open Stress.Fixed.Construction.Mesh.Root
variable {H d C D M : ℝ} {B : ℕ → ℝ} {k start j' : ℕ}

open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root.Block (region)
variable {p Z : ℝ} {r : ℕ}

open Critical QFTInfra.Foundation
open Planar.Recovery (Cut)
open Planar.Recovery.Cell (Row atom)
open Planar.Recovery.Strong.Mesh (field)
open Shield.Frontier (Bounded)
open Spherical.Pressure (Tower)
open scoped Topology
local notation "axis" => (atTop.curry atTop : Filter (ℕ × ℕ))


set_option maxHeartbeats 1300000 in
theorem Pairing.local_density {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    {μ : FieldLaw 2} {Δ : ℝ} {cuts : ℕ → Cut} {shell : Set (Point 2)}
    {inner : ℕ → Set Site} {payoff : (Probe → ℝ) → ℝ} {l : ℕ}
    (h : Pairing Z (common payoff μ Δ) C R)
    (raw : IsRawField S) (tend : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ))
    (conformal : Stress.ConformalLaw μ Δ)
    (reflection : Planar.Recovery.Layer.Match.Sphere.Positive μ Δ)
    (sensors : Planar.Recovery.Block.Generates shell μ cuts)
    (punctured : 0 ∉ shell) (short : ∀ x ∈ shell, Critical.Interaction.radius x < 1)
    (complete : Planar.Recovery.Block.Distance.One inner
      (fun i => (region 0 (y.L (j,i)) (box (combine r m)) : Set Site)ᶜ) ν S z a cuts)
    (cover : ∀ᶠ i in atTop, (region 0 (y.L (j,i)) (box (m+R+1)) : Set Site) ⊆ inner i)
    (reaches : ∀ᶠ i in atTop, Extract.Plane (f.rows (j,i)) (y.P (j,i)) v r)
    (small : ∀ᶠ i in atTop, (3/2:ℝ)^((f.layout (j,i)).leaf.card) ≤ p)
    (hp : 0 < p) (cells : ((box r).card:ℝ) ≤ D*Energy.volume R)
    (hz : 0 < Z) (denom : ∀ᶠ i in atTop, Z/2 ≤ normalizer f t (j,i))
    (meas : Measurable payoff) (bounded : ∀ x, payoff x ∈ Set.Icc (0:ℝ) p)
    (entries : ∀ k (q : Row k), Tendsto (fun i =>
      ∫ σ in atom cuts k (field S z (a i)) q, outer y (j,i) p v r σ ∂ν.toMeasure) atTop
        (𝓝 (∫ ω in {ω | Planar.Recovery.Cell.read cuts k ω = q},
          cutoff payoff p (Reflection.read (reflectedAt Δ) ω) ∂μ.toMeasure)))
    (hr : ∀ᶠ i in atTop, Extract.Plane (f.rows (j,i)) (y.P (j,i)) v l) :
    ∀ᶠ i in atTop, Energy.Density ν (snapshot y t (j,i) v l).toMeasure (y.L (j,i))
      (m+R+1) (exp (Energy.volume R*(2*max D C+12))) := by
  have hd := h.paired.bound h.orbit h.point h.follow h.interior h.tiny h.capacity
  rw [h.partition] at hd
  have hH := h.upper
  have ht := (probe reflection conformal punctured short sensors
    (cutoff_bound hp meas bounded) (cutoff_cost hp hH hd)).tables entries
  let M := (((3/2:ℝ)^(box r).card*2)*p/Z)
  have hC : M*(3*(2*boxCost h.H h.n*Z/p)) ≤ exp (Energy.volume R*(2*max D C+12)) := by
    unfold M
    rw [cancellation hp hz]
    have hu := Nat.cast_nonneg (α := ℝ) (Energy.volume R)
    exact price_volume (cells.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))
      (h.initial.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu))
      (h.terminal.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hu)))
  refine transfer (ρ := fun i => (snapshot y t (j,i) v l).toMeasure)
    (L := fun i => y.L (j,i)) (n := m+R+1) (by unfold M; positivity)
    (by unfold boxCost; positivity) hC raw tend sensors complete ht ?_ cover ?_
  · filter_upwards [reaches,small] with i hi hs
    exact ⟨outer_measurable y hi hp,unit y hi hp hs,outside y hi _⟩
  filter_upwards [reaches,denom,hr] with i hi hn h'
  intro X hx _
  rw [snapshot_eq y t _ h']
  exact Cap.bound y t hi h' hp hz hn hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! Resolve the pressure, normalization, cap geometry, and true
spin restriction at a fixed spherical depth. The magnetic cut is
chosen from the punctured cube after the position is fixed. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

open UniqueCFT.Report (Law)
open Joining.Experiment (Sample)
open Joining.Experiment.Reading (Follow weighted exterior_test exact_outer)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] [Nonempty A]
    {H : Word A m → Law A} {a : ℕ → Sample A m}
    {B : Reference.Sensor (Field 2) (Word A m)}
    {hν : IsFreeBoundaryState betaChi ν} {j₀ : ℕ → ℕ}
    {Z : Finset Site} {r : ℕ}
    {w : ↥Z → Word A m → ℝ}

open Joining.Experiment (Pixels Profile)
open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {τ δ H₀ κ η : ℝ} {n : ℕ} {T : ℕ → Tilt (Word A m)}
    {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {r₀ : Carrier.Tier.Route A (Word A m)}
    (p : ℕ × ℕ → Pixels A) (σ₀ : Ω) (h : ∀ n, (T n).Disk δ H₀) (ht : |τ| < δ)
    (K : ℕ × ℕ → ℕ → Site → Word A m → Law A)
    (y : ∀ i, Profile ν r₀ κ η (D i))


open Carrier Reference
open Reflect.Readout (expect)
variable {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {J : Word A m → Law V} {b : V → A} {G₀ : Balance.Book (Word A m) V}
    (t : Balance.Track A r₀ J b G₀)

open Translation.Placement (install Outer margin)
open Recovery.Layer.Match
open Inversion (cap)
variable {W : Reader (Word A m)} {C : ℝ} {η₀ : RealTest} {c : Spacing}
    {K₀ : ℕ}

variable {B₀ : Outer (normalizedLaw Q) W n (s n) (T n).zone}
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

set_option maxHeartbeats 3000000 in
theorem fixed_disk (hS : IsRawField S) (hΔ : Stress.ConformalLaw Q Δ)
    (hP : Sphere.Positive Q Δ)
    (hf : η₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S η₀)
    (hc : (Meet.Restart.joint hν S η₀ Q c).NeBot)
    (hm : 0 < m) (hj : Tendsto j₀ atTop (Chain.axis ν S η₀ Q m L))
    (hμ : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    (hg : Realization ρ.toMeasure ν.toMeasure (normalizedLaw Q) π G
      (fun i => Translation.Placement.sample hν S m L (j₀ i)))
    (ha : ∀ z ∈ (((T n).zone ∪ box (s n))), Follow ρ.toMeasure (fun i => ((Pixels.samples p σ₀ h ht s D)) (n,i))
      r₀.kernel (install B₀) π (shrink Δ m ∘ G) z)
    (hy : ∀ᶠ i in atTop, ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).L (n,i) = Chain.radius m L (j₀ i))
    (h₀ : ∀ x : ↥(((T n).zone ∪ box (s n))) → Word A m, Tendsto
      (fun i => (((Pixels.samples p σ₀ h ht s D)) (n,i)).moment ν r₀.kernel (((T n).zone ∪ box (s n))) x) atTop
        (𝓝 (entries (T n).base (((T n).zone ∪ box (s n))) x)))
    (h₁ : ∀ᶠ i in atTop, Extract.Plane (((Sample.family r₀.kernel ((Pixels.samples p σ₀ h ht s D)) hν K)).rows (n,i)) (((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).P (n,i)) v ((Square.erase K₀ (m+R+1))))
    (hk : 2 ≤ K₀) (hw : Meet.Restart.Tight W)
    (hx : 2*(width ((Square.size (m+R+1))):ℝ) + ‖v‖ ≤ margin n)
    (hr : Reflected Q Δ (T n) τ (install B₀) (s n) K₀ v R C) :
    ∀ l : ℕ, (∀ᶠ i in atTop, Extract.Plane (((Sample.family r₀.kernel ((Pixels.samples p σ₀ h ht s D)) hν K)).rows (n,i)) (((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).P (n,i)) v l) →
      ∀ᶠ i in atTop, Energy.Density ν (snapshot ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)) t (n,i) v l).toMeasure
      (((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).L (n,i)) (m+R+1)
        (Real.exp (Energy.volume R*(2*max (Square.price K₀ m) C+12))) := by
  intro l hl
  obtain ⟨hv,f,hf',hb,he,⟨a⟩⟩ := Cap.insert h ht hΔ hP hk hw B₀ hx hr
  obtain ⟨cuts,hu⟩ := Recovery.Block.generates Square.shell (normalizedLaw Q)
  refine Pairing.local_density ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)) t
    (z := zoom (axialUnit hν) Δ (Square.size (m+R+1)))
    (a := fun i => Square.unit (m+R+1) (Chain.radius m L (j₀ i)))
    (inner := fun i => (rect (Square.corners (m+R+1) (((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).L (n,i))) : Set Site))
    a hS (axis_tend hν hS hΔ hf hQ hc hm hj (Square.size (m+R+1)))
    (Sphere.conformal_map hΔ _) (Sphere.positive_map hP _) hu Square.punctured Square.small
    (Square.actual hν hS hf hQ hc hm hj hΔ hμ hu (Square.wide K₀ _) hy)
    (.of_forall fun _ => Square.cover _ _) h₁ (.of_forall fun _ => le_rfl)
    (Inversion.cap_pos _) (Square.cells _ _ _) (partition_pos h ht)
    (denominator p σ₀ h ht K t h₀) hf' hb ?_ hl
  exact fun _ q => entry p σ₀ h ht K y (Inversion.cap_pos _) hS hΔ hg ha hy hv hu hf' he q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
