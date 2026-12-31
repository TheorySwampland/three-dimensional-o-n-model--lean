module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Aligned
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Slit.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Pose.Buffer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport

/-! Move the six thermal collar projections through the interior and
exterior limits with a positive margin on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge

open Critical Filter MeasureTheory UniqueCFT.Entropy
open Planar.Recovery.Plane.Contact (collarRegion collarRegion_open planePosition
  exceptional reached_of_eventually_le eventually_collar_information)
open Planar.Recovery.Plane.Footprint (J)
open Equator.Plane.Bridge (Config)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2}
    (r : Surface.Realization ρ β μ π g (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (hi : Opening.Expands r)
    {L T : Finset ℂ} {u v t : ℝ} {e : ℕ → ℝ}
    {p : ℕ → Sweep.Site → ℂ} {A : Fin 6 → ℕ → Set Sweep.Site}

include hS hβ hi in
theorem buffered_transport (hu : 0 < u) (hv : 0 < v) (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, ∀ x, dist (p n x) (planePosition (a n) x) ≤ e n)
    (hA : ∀ᶠ n in atTop, ∀ i : Fin 6,
      p n ⁻¹' collarRegion L T u v i t ⊆ A i n ∧ A i n ⊆ p n ⁻¹' closure (collarRegion L T u v i t))
    (ht : ∀ i : Fin 6, t ∉ exceptional μ (collarRegion L T u v i)) :
    ∀ i : Fin 6, Opening.Transports ρ β μ π g
      (fun n => Recovery.Cell.information (Equator.Plane.place '' A i n))
      (J μ (collarRegion L T u v i t)) := by
  intro i
  refine Opening.transport r hS hβ (fun _ => Recovery.Cell.information_le _) (ht i)
    (fun s _ => collarRegion_open L T u v i s) ?_ ?_
  · intro s hs c δ hδ hc x hx hb
    have hle := eventually_collar_information hu hv hs (lt_add_of_pos_right t zero_lt_one) he hp hA
    exact reached_of_eventually_le r.field _ _
      (hle.mono fun n h => MeasurableSpace.comap_mono ((h i).1))
      (Opening.interior r hi (collarRegion_open L T u v i s) c δ hδ hc x hx hb)
  intro w hw k hk C hC W hW hb f hf y hy
  have hc := Guard.corner Current.bounded_twist
  obtain ⟨z,hz,hz'⟩ := Opening.Exterior.collar r hS hβ (Opening.plane r hS hβ hc)
    hc (Guard.slit_of_twist Current.bounded_twist) L T hu hv i w hw
  have hle := eventually_collar_information hu hv (sub_lt_self t zero_lt_one) hz.1 he hp hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hk.tendsto_atTop.eventually (hle.mono fun n h => (h i).2))
  have hm : StrictMono (fun j => k (j+N)) := fun _ _ h => hk (Nat.add_lt_add_right h N)
  exact hz' _ hm C hC (fun n => W (n+N))
    (fun n => (hW (n+N)).mono (hN _ (Nat.le_add_left N n)) le_rfl)
    (fun n => hb (n+N)) (fun n => f (n+N)) (fun n => hf (n+N)) y
    (fun x => (hy x).comp (tendsto_add_atTop_nat N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge
end
