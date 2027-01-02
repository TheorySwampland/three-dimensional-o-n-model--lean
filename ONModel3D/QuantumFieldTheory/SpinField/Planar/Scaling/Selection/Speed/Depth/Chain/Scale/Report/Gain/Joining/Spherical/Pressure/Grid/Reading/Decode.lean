module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Summation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Gather

/-! Decode inside the common real algebra, one parent support at a time.
The equality can therefore be multiplied by any other measured factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Spherical.Projection.Carrier.Common E)) (y : Record n ha (Spherical.Projection.Carrier.Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000

open Pressure.Convolution (Carried lift)
open Spherical.Projection.Registration (vacuum)
open Seed.Cap.Occupied

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable (r : ℝ)

local notation "σ" => 1/((n*b:ℕ):ℝ)
local notation "ρ" => 1/(n:ℝ)
local notation "τ" => (ρ)/2

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Spherical.Projection.Carrier.Common E) (Spherical.Projection.Carrier.Common E) k b p c D H)
    (he : x.Even m)

local notation "ℓ" => letter M r E x.width w.positive p D k
local notation "ℓ₀" => letter M r E y.width w.positive p D k
local notation "Y" => (x.axis m he)
local notation "Ω" => Spherical.Projection.Carrier.Common E
local notation "λ₀" => (step_pos w.width)
variable (v : Body (n*b) ha (Spherical.Projection.Carrier.Common E))
theorem packet_class (t : Finset (Cluster (n*b))) (ht : t.Nonempty)
    (ha' : M.Apart Cell.center (τ) (fun j : t => unionChild (Draw.payload j.val)))
    (h₁ : ∀ j ∈ t, Carried (near M n (unionChild (Draw.payload j)))
      (total (q.assigned x y a m he v j)))
    (h₂ : ∀ j ∈ t, Carried (M.Valid Cell.center (ρ) (Draw.site a w.positive j))
      (total (q.assigned x y a m he v j))) :
    (∏ j ∈ t, Interpret.placed x y a q m he v (ℓ) j) =
      unscale M r y.width b p k (t.biUnion (Draw.site a w.positive))
        (q.packetAt x y a m he v t ht) := by
  let site := Draw.site a w.positive
  let d := fun i j : Cell n => Classical.propDecidable (i = j)
  let s := @Finset.biUnion _ _ d t site
  refine Eq.trans (b := unscale M r y.width b p k s (q.packetAt x y a m he v t ht)) ?_
    (congrArg (fun e => unscale M r y.width b p k (@Finset.biUnion _ _ e t site)
      (q.packetAt x y a m he v t ht)) (Subsingleton.elim d _))
  let z := q.assigned x y a m he v
  have hg := Convolution.gather_lift w.S (w.P s) λ₀ r t ht ha' z h₁ h₂
  have hw := Spherical.Projection.Carrier.positive (base w) p k s.card
  let _ : DecidableEq (Cell n) := d
  let y₀ := Spherical.Projection.Carrier.gather
    M Cell.center (ρ) w.S (w.P s) t site ht (fun j => z j.val)
  have hc : q.packetAt x y a m he v t ht =
      Spherical.Projection.Price.weight b p (4*k) s.card • y₀ := rfl
  rw [hc,map_smul]
  refine Eq.trans (prod_congr rfl fun j _ => placed_at x y a r q m he v j) ?_
  refine hg.symm.trans ?_
  change lift M λ₀ r (total y₀) =
    _ • ((Spherical.Projection.Price.weight b p (4*k) s.card)⁻¹ • lift M λ₀ r (total y₀))
  exact (smul_inv_smul₀ hw.ne' _).symm

variable [CompleteSpace E]

theorem decode_at (hA : 3*M.radius ≤ A) (hv : ‖v‖ ≤ R+R)
    (h₁ : ∀ j ∈ Draw.domain n b ha, Carried (near M n (unionChild (Draw.payload j)))
      (total (q.assigned x y a m he v j)))
    (h₂ : ∀ j ∈ Draw.domain n b ha, Carried (M.Valid Cell.center (ρ) (Draw.site a w.positive j))
      (total (q.assigned x y a m he v j)))
    {i : Finset (Cell n)} (hi : i ∈ active n A ha) :
    (Draw.registration x y w a).result (Interpret.placed x y a q m he v (ℓ)) i =
      Interpret.first y.board (ℓ₀) ((q.paired x y a m he).transfer v) i := by
  rw [Reading.first M r y w.positive p D k _ hi]
  refine q.decode_coordinate x y a m he hv (Interpret.placed x y a q m he v (ℓ))
    (unscale M r y.width b p k) ?_ hi
  intro t ht hn
  have hs : t ⊆ Draw.domain n b ha := ((q.paired x y a m he).nonempty ht).1
  have hd : (Fusion.lift (blocks (graph (close n b A ha))) Draw.payload).Allowed t :=
    (mem_filter.mp ht).2
  exact packet_class x y a r q m he v t hn (selected_gap hA hd)
    (fun _ hj => h₁ _ (hs hj)) (fun _ hj => h₂ _ (hs hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
