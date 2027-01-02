module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Location.Scale

/-! The actual relay has the prescribed fronts, rears and local inverse
matrices at every interior sphere. This holds for every completion of
the observations on legs away from those spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow TreeJet Critical Reference
open Flow.Mark (Book Leg)
open WordJet (Direction)
open QFTInfra.Foundation (Point)
open Reconcile
open Relay.Layout (Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {b : Book κ} {F : Frame κ}
    {d r : Spacing} {n i : ℕ} {q : Sphere}

omit [Fintype κ] [DecidableEq κ] in
theorem sink_stage (hq : d * Relay.Layout.level F.ratio r n = q.2) (hi : i ≤ n) :
    F.sink (n-i) q = stage F q.1 d r i := by
  refine Prod.ext rfl (Subtype.ext ?_)
  have ha := Location.advance (d := d) (F := F) (r := r) (i := i) rfl (n-i)
  rw [Nat.add_sub_of_le hi] at ha
  change (d * Relay.Layout.level F.ratio r n).val = _ at ha
  change F.ratio.val^(-((n-i:ℕ):ℤ)) * q.2.val = (d * Relay.Layout.level F.ratio r i).val
  rw [← hq,ha,zpow_neg,zpow_natCast,mul_left_comm,
    inv_mul_cancel₀ (pow_ne_zero _ F.ratio.property.ne'),mul_one]

variable {A : Type} [Fintype A] {m N j B : ℕ} {R ρ : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site}
    (h : Relay.Layout.Context K N j B n p R ρ F b ε r)
    (Q : Model (↥(Relay.Layout.domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)
    {V : Leg → (↥(Relay.Layout.domain m j) → A) → Direction}

theorem mounted_to {N₀ : ℕ} (he : F.ends = b.ends) (hq : d * Relay.Layout.level F.ratio r n = q.2)
    (hv : Matching F b q.1 d r N₀ (Endpoint.measured h f) V) (hn : n ≤ N₀+1) :
    Mounted b F (h.system Q f g) V q n := by
  intro i hi
  rw [sink_stage hq hi.le]
  have him : i ≤ N₀ := by omega
  have hf (a : κ) := (hv.front he him a).trans (Endpoint.system_inside h Q f g he hi a).symm
  have hg (a : κ) := (hv.rear he him a).trans (Endpoint.system_outside h Q f g he hi.le a).symm
  refine ⟨hf,hg,fun a c => ?_⟩
  rw [Dynamic.dual,Endpoint.system_inverse h Q f g hi]
  have heq : Dynamic.pairing b (reader (h.system Q f g).law V) (stage F q.1 d r i) =
      Matrix.of fun j k => Q.law
        ((h.system Q f g).outside i j * (h.system Q f g).inside i k) := by
    ext j k : 1
    rw [Dynamic.pairing,Matrix.of_apply,reader_apply,map_mul,hg,hf]
    rfl
  rw [heq]

theorem mounted (he : F.ends = b.ends) (hq : d * Relay.Layout.level F.ratio r n = q.2)
    (hv : Matching F b q.1 d r n (Endpoint.measured h f) V) :
    Mounted b F (h.system Q f g) V q n :=
  mounted_to h Q f g he hq hv (Nat.le_succ n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
