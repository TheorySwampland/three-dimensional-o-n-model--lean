module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith

/-! On the physical source the symmetric belt measurements exist and
converge simultaneously at the three disks. Calibration can therefore
be done directly on their measured sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Metric
open Loop (patch)
open Loop.Ratio (radius)
open Loop.Time
open Surface (State)
open Refined.Dyadic (step Choices)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {t : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {v : ℕ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

def AtDisk (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (j : Location)
    (v : ℕ → ℝ) : Prop :=
  Measurements (Table.net G z) x G.vacuum (radius z) j.center (j.size (radius z)) (step (t z)) v

def sum (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (j : Location) :=
  double (Table.net G z) x G.vacuum (radius z) (step (t z)) (j.disk (radius z))

def Fits (G : Ground H) (x : H) (z : ℝ × ℝ) (j : Location) (y : ℝ) : Prop :=
  (1 + Real.cos (j.angle z) ^ 2) *
    difference (Table.net G z (j.disk (radius z))) x G.vacuum = -(2*Real.cos (j.angle z)*y)

def Realized (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (j : Location) : Prop :=
  (∃ v, AtDisk G x t z j v) ∧ (∀ v, AtDisk G x t z j v → Tendsto v atTop (𝓝 (sum G x t z j))) ∧
    (Fits G x z j (sum G x t z j) → j.measured G x t z)

theorem realized [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V) (hd : Cell.Dilates G)
    (h : State G x (orbit z)) (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1)
    (hz : z ∈ patch) (ht : Choices G x t) (ho : Reading.Ordinary (Table.net G z) x G.vacuum (radius z))
    (j : Location) (g : Target (Table.net G z) (radius z) j.center (j.size (radius z))) :
    Realized G x t z j := by
  obtain ⟨v,hv,_⟩ := measures (L := fun _ (_ : Unit) => j.disk (radius z)) q hd h hΩ hx ho g
    (ht z hz).2.1.1 (.of_forall fun _ _ => j.window hz)
  have hw := j.window hz
  have hb := j.budget hz ht
  refine ⟨⟨v,hv⟩,?_,?_⟩
  · intro u hu
    unfold sum
    rw [j.disk_eq] at hw hb ⊢
    exact Measurements.limit hu h hw hb
  intro hy
  refine accurate (v := fun n => part (Table.net G z (ball j.center (j.size (radius z)))) x G.vacuum (v n)) h hw hb ?_ (j.interior hz) hy
  rw [j.disk_eq]
  exact hv.sequence

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ _ _ => ∀ᶠ T in atTop, ∀ t, Choices G (ξ T) t →
      ∀ θ : ℝ, ∀ᵐ r : ℝ, (θ,r) ∈ patch → ∀ j, Realized G (ξ T) t (θ,r) j) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (τ n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (τ n)
  have hd := scaled hν hS p P τ ht hl hn U hu W hW K hD hY
  have hs := Corner.circles hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hi := Strong.narrow hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  obtain ⟨hv,hy⟩ := Read.Cut.atomic hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hf := q.pairs.exterior (Light.Plane.nested_le U hW) (ht.mono_left hu)
    q.unit q.planar q.outer
  have ho := Reading.eventually_ordinary q hf (fun _ => Sphere.vector_norm ..) hi
    (by linarith only [(prepare_dimension hν hS hp hP hΔ).2])
  filter_upwards [ho,hy] with T hm he t ht θ
  filter_upwards [Location.targets q hd θ] with u hu hz j
  exact realized q hd ⟨⟨q.planar,q.circles⟩,hs,orbit_pos hz,he,hv⟩ q.unit (Sphere.vector_norm ..)
    hz ht (hm _ hz) j (hu hz j)

def Calibrated (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ᶠ T in atTop, ∀ t, Choices G (ξ T) t → ∀ θ : ℝ, ∀ᵐ r : ℝ,
    (θ,r) ∈ patch → ∀ j v, AtDisk G (ξ T) t (θ,r) j v →
      ∃ y, Tendsto v atTop (𝓝 y) ∧ Fits G (ξ T) (θ,r) j y

theorem traces (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : OnSource hν hS hp P (fun G ξ _ _ => Calibrated G ξ)) :
    OnSource hν hS hp P (fun G ξ _ _ => Traces G ξ) := by
  intro hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he := physical hν hS hp hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  have hb := h hP Δ hΔ hc τ ht hl hn U hu W hW ρ hρ x X r K hD hY
  unfold Traces
  filter_upwards [he,hb] with T h₁ h₂ t ht θ
  filter_upwards [h₁ t ht θ,h₂ t ht θ] with u h₃ h₄ hz j
  obtain ⟨⟨v,hv⟩,hu,ha⟩ := h₃ hz j
  obtain ⟨y,hy,hm⟩ := h₄ hz j v hv
  rw [tendsto_nhds_unique hy (hu v hv)] at hm
  exact ha hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
end
