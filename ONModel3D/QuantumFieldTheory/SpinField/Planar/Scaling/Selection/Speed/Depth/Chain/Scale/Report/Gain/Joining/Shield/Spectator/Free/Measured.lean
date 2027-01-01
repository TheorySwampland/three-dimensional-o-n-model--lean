module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Term

/-! Realize both estimates by the same density on the actual normalized field. In separated configurations keep its microscopic origin against every bounded continuous exterior observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (Guard response project views CylinderBound bounded_project)
variable {m : Mesh ν S p Q 1} {Y : Field 2 → ℝ} {μ : FieldLaw 2}
    {T : Table} {v : Field 2 → ℝ} {U : Set (Point 2)} {M N : ℝ}

open Mobius.Table (diagram)
variable {u r : ℝ}


def Probed (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q 1) (O : Set (Point 2))
    (T : Table) (v : Field 2 → ℝ) : Prop :=
  ∃ W : Ultrafilter ℕ, (W : Filter ℕ) ≤ atTop ∧ ∀ Y ∈ views O,
    Tendsto (response ν S (axialUnit hν) m.spacing ((rounded m).read hν T) Y) (W : Filter ℕ)
      (𝓝 (∫ ω, Y ω * v ω ∂(normalizedLaw Q).toMeasure))

def MeasuredAt (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q 1)
    (Δ : ℝ) (k : Kit κ) (B D H q : ℝ) (O : Set (Point 2)) (x : Data s)
    (v : Field 2 → ℝ) : Prop :=
  Measurable v ∧ (∀ ω, |v ω| ≤ D^endpoints s * H^marks s) ∧
    CylinderBound (normalizedLaw Q) O v (D^endpoints s * q^marks s) ∧
    (∫ ω, v ω ∂(normalizedLaw Q).toMeasure) = diagram (normalizedKernel Q) Δ k B x ∧
    (Clear B x O → Probed hν m O (reading Q Δ k B x) v)

def inspect (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν S p Q 1)
    (Δ : ℝ) (k : Kit κ) (B : ℝ) (x : Data s) (Y : Sight O) (i : ℕ) : ℝ :=
  if Clear B x O then
    response ν S (axialUnit hν) m.spacing ((rounded m).read hν (reading Q Δ k B x)) Y.val i
  else (∫ ω, Y.val ω ∂(normalizedLaw Q).toMeasure) * diagram (normalizedKernel Q) Δ k B x

theorem inspect_bounded (h : Estimate hν S p Q Δ k A B D H q) (hS : IsRawField S)
    (hb : 0 < B) (m : Mesh ν S p Q 1) (hx : Valid A B x) (Y : Sight O) :
    ∃ K, ∀ n, |inspect hν m Δ k B x Y n| ≤ K := by
  by_cases hc : Clear B x O
  · simp only [inspect,ite_eq_left hc]
    exact (h.low x hx).uniform hS (hc.apart hb) (rounded m) Y
  simp only [inspect,ite_eq_right hc]
  exact ⟨_,fun _ => le_rfl⟩

theorem inspect_limit (h : Estimate hν S p Q Δ k A B D H q)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : 0 < B) (m : Mesh ν S p Q 1)
    (ht : Tendsto (fun n => law ν S (axialUnit hν) (m.spacing n)) atTop (𝓝 (normalizedLaw Q)))
    (hx : Valid A B x) (W : Ultrafilter ℕ) (hW : (W : Filter ℕ) ≤ atTop) :
    ∃ v, MeasuredAt hν m Δ k B D H q O x v ∧
      ∀ Y : Sight O, Tendsto (inspect hν m Δ k B x Y) (W : Filter ℕ)
        (𝓝 (∫ ω, Y.val ω * v ω ∂(normalizedLaw Q).toMeasure)) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,m.vanishing,m.law⟩
  have htot := h.total hS hp (rounded m) hx
  have hlo := (h.low x hx).total_bound (rounded m) htot
  by_cases hc : Clear B x O
  · have hg := (h.low x hx).guarded hS (hc.apart hb) (rounded m)
    obtain ⟨v,hm,hb',hv,hd⟩ := Guard.paired hS ht hW (fun _ => Table.sample_bounded _ _ _)
      hg ((abs_nonneg _).trans hlo) (fun _ hY => h.high x hx hc (rounded m) hY)
    refine ⟨v,⟨hm,hb',hd,?_,fun _ => ⟨W,hW,hv⟩⟩,fun Y => ?_⟩
    · have hh := hv _ (clear O).property.1
      change Tendsto (fun j => Zoom.response ν S (axialUnit hν) m.spacing
        ((rounded m).read hν (reading Q Δ k B x)) (clear O).val j) _ _ at hh
      simp only [Zoom.response,Zoom.project,clear,mul_one,one_mul] at hh
      exact tendsto_nhds_unique hh (htot.mono_left hW)
    change Tendsto (fun i => inspect hν m Δ k B x Y i) _ _
    simp only [inspect,ite_eq_left hc]
    exact hv Y.val Y.property.1
  let a := diagram (normalizedKernel Q) Δ k B x
  refine ⟨fun _ => a,⟨measurable_const,fun _ => hlo,?_,?_,fun h => (hc h).elim⟩,fun Y => ?_⟩
  · intro Y _ hy
    have hg : ∀ ω, ‖Y ω * a‖ ≤ |a| := fun ω => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hy _)
    have hh := norm_integral_le_of_norm_le_const (μ := (normalizedLaw Q).toMeasure)
      (f := fun ω => Y ω * a) (.of_forall hg)
    rw [Real.norm_eq_abs,probReal_univ,mul_one] at hh
    exact hh.trans (h.vacuum hS hp hQ hx)
  · rw [integral_const,probReal_univ,one_smul]
  change Tendsto (fun i => inspect hν m Δ k B x Y i) _ _
  simp only [inspect,ite_eq_right hc,integral_mul_const]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
