module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Narrow.Free

/-! Use the unperturbed array on an unregistered parent, in the same narrow exterior as the marked rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary

open Network Network.Flow Finset Acceleration Calibration
open Letter.Period.Magnetic
open Slot (Room Mass Local point)
open Support (Space Fiber Layout)
open Initial (Tested)
open Cluster (Scheme)
open Parent (Length Entries)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {η : Wide} {u r H δ γ t : ℝ} {m n : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ) (h : Room F u η γ) (z : Site)

local notation "v" => r*(1/2+δ)
set_option maxHeartbeats 1200000
open Report (zone)
open Symmetry.Cube (Cover probe)
open Initial.Place (Invariant)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Exterior (Reading Separation)

variable {A : Type} [Fintype A] {o : F.Tables}
    (b : Gap.Physical.Block F m u t)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u) (pad : A)
    (K : Word A m → Law A)
    {T : Space F (r*(1/2+δ)) r {z} →L[ℝ] ℝ} {O : Family}

def Stationary (o : F.Tables) : Prop :=
  ∀ O, Symmetry.Cube.Cover F u O → ∀ a, (∑ w, Gap.Array.extend (zone m t) pad
      (Gap.Array.row (b.test η h.fit.one (probe h o O)) (fun _ => W)) w *
        (K w).mass a) = probe h o O (W a)

def stock (t : ℝ) (η : Wide) (a : A) :=
  Parent.Free.emptyPacket g l z (zone m t) d W pad (fun w => (K w).mass a) η

include b in
theorem observe (hT : Reading η o O T) (hO : Separation F (r*(1/2+δ)) r {z} O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hw : Stationary h b W pad K o) (a : A) :
    T (stock g l z d W pad K t η a) = T (includeSite g z (plate g l z η (W a))) := by
  rw [include_plate g l h z,hT.at_parent hi hO h g.room,stock]
  have he := hO.recenter (mem_singleton_self z)
  rw [Parent.Narrow.restored l h o hi he,Parent.Narrow.free_read g l z h o b d W pad _ he hi]
  exact hw _ (Parent.Narrow.outside l he) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary
end
