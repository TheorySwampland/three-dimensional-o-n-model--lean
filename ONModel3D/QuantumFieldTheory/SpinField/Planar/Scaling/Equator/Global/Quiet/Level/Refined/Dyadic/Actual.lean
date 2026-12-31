module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Surface.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Weighted
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith

/-! Select an initial spacing at each latitude. Measurability of
this choice is irrelevant. The physical readings are already
integrable before the initial spacings are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set
open Loop (patch latitude Weight)
open Loop.Time
open Loop.Ratio (radius)
open Physical (core hull)
open Reading (EndValue ExactAt Ordinary arcMean)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {F : ℝ → ℝ} {Δ T b : ℝ}
    {η t : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {n : ℕ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

def Choices (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ z ∈ patch, t z ∈ Ioo (1:ℝ) 2 ∧
    Surface.Regular (Table.net G z) x G.vacuum (Loop.Ratio.radius z) (step (t z)) ∧
    Surface.Budget (Table.net G z) x G.vacuum (Loop.Ratio.radius z) (step (t z)) (Physical.arc 0 0 (Loop.Ratio.radius z))

def region (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  Surface.one (Table.net G z) x G.vacuum (Loop.Ratio.radius z) (step (t z))

def profile (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (n : ℕ) : ℝ :=
  Surface.ends (Loop.Ratio.radius z) n (region G x t z)

def Decays (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ᶠ T in atTop, ∀ z ∈ patch, Decay (Table.net G z) (ξ T) G.vacuum

theorem chosen (h : ∀ z ∈ patch, Decay (Table.net G z) x G.vacuum) :
    ∃ t, Choices G x t := by
  classical
  have he := fun (z : ℝ × ℝ) (hz : z ∈ patch) => regular (h z hz) (ratio_mem hz)
  let t (z : ℝ × ℝ) := if hz : z ∈ patch then (he z hz).choose else 0
  refine ⟨t,fun z hz => ?_⟩
  unfold t
  rw [dite_eq_left hz]
  exact (he z hz).choose_spec

theorem profile_eq [TopologicalSpace.SeparableSpace H] (h : Surface.State G (ξ T) (orbit z))
    (hΩ : ‖G.vacuum‖ = 1) (hz : z ∈ patch) (hx : ‖ξ T‖ = 1) (hg : Corner.Rotations G ξ)
    (ho : Ordinary (Table.net G z) (ξ T) G.vacuum (Loop.Ratio.radius z))
    (hn : 0 < n) (he : ExactAt (Table.net G z) (Loop.Ratio.radius z) n)
    (ht : Choices G (ξ T) t) (hv : EndValue G (ξ T) z n b) :
    b = profile G (ξ T) t z n := by
  classical
  obtain ⟨a,ha,hc⟩ := (hv.and (Reading.eventually_clear hn)).exists
  obtain ⟨K,_,_,m,hm⟩ := ha
  have hd := Reading.display m.chart.net n m.ratio m.step K
  refine hm.trans ((m.decomposition hg hz hn hc hd he).symm.trans ?_)
  exact Surface.table h hΩ hz hx hg ho hn he (ht _ hz).2.1

def Matches (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, ∀ᵐ r : ℝ, (θ,r) ∈ patch → ∀ n : ℕ, 0 < n → ∀ b,
    EndValue G x (θ,r) n b → b = profile G x t (θ,r) n

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : OnSource hν hS hp P (fun G ξ _ _ => Decays G ξ)) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop,
      ∃ t, Choices G (ξ T) t ∧ Matches G (ξ T) t) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hd := scaled hν hS p P τ ht hl hn U hu W hW K hD hY
  have hg := Disk.rotations hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hb := h hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have ho := Reading.eventually_ordinary q hf (fun _ => Sphere.vector_norm ..) hi
    (by linarith only [(prepare_dimension hν hS hp hP hΔ).2])
  filter_upwards [ho,hy,hb] with T hm he hc'
  obtain ⟨t,ht⟩ := chosen hc'
  refine ⟨t,ht,fun θ => ?_⟩
  filter_upwards [Reading.almost_exact q hd θ] with u hu hz n hn b hv'
  exact profile_eq ⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,he,hv⟩ q.unit hz (Sphere.vector_norm ..)
    hg (hm _ hz) hn (hu hz n) ht hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic
