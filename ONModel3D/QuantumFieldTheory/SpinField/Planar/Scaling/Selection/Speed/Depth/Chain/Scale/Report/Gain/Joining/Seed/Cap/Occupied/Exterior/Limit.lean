module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Repeat

/-! Identify the projected branch at the physical base by convergence of the actual field probabilities on every retained layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior

open Network Network.Flow Finset MeasureTheory Critical Reference
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Admissible Represents Moments)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Letter.Period.Magnetic.Recovery
open Network.Flow.Slot (Mass Local)
open Precision.Visit (Same together displacement)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v q B Δ : ℝ} {n k : ℕ}
    {D : Set (Point 2)} {L : Layout F u v n}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {o : F.Tables} {R : Mass F v →L[ℝ] ℝ}

open Letter.Period.Magnetic.Report (Step vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Sensor (step Approaches)
open Precision.Visit (Advances update_array read_children conditional read_integrable viewed
  read_equal flatten_word)

variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    {Y : A → Mass F u} {U : Reader A} {Z : Field 2 → ℝ}
    (hμ : Stress.ConformalLaw μ Δ)
    (hR : Admits D B θ o hA hu R) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r)

open Letter.Period.Magnetic.Initial (Polynomial joint)
open Recovery.Letter.Restart.Symmetry (Group3)
open Filter
open scoped Topology
variable (ρ : Group3 →* Equiv.Perm A)
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
    {X : Table.Map F.Tone → A → Mass F u} {T : Reader A}
local notation "P" => Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ

include hR hμ hc hk in
theorem attract (ht : S.η = θ) (hy : Measures D B θ hA hu R Δ μ Y U Z)
    (hZ : Letter.Period.Magnetic.Initial.Moments μ Z) (ha : Advances S θ hA hu o K P)
    (hs : ∑ a, Y a = vacuum F u θ) (hp : P Y = Y)
    (hX : S.Branch P Y X)
    (hT : Approaches μ (fun n => (step Δ K)^[n] U) T) :
    Measures D B θ hA hu R Δ μ (X S.op.base) T Z := by
  intro n L hL w hw a
  have hx := hX.2.2.1
  let U₀ := fun l => (S.action P S.op.base)^[l] Y
  have hh : Tendsto (fun l i => U₀ l (a i)) atTop (𝓝 (fun i => X S.op.base (a i))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx (a i)
  have hv := ((R.continuous.comp (L.product θ hA hu).cont).tendsto _).comp hh
  have hl := steps S hμ hR hc hk ρ ht hy hZ ha hs hp
  exact tendsto_nhds_unique hv ((Precision.Visit.field_limit hT
    (hZ.square.integrable (by norm_num)) (fun i => (hw i).preserves) a).congr
    fun l => (hl l _ L hL w hw a).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior
end
