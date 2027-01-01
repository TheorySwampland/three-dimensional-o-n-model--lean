module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Delay

/-! A free parent forms a narrow ordinary slot even when immediately adjacent to a marked or retained cell. -/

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

variable {T' : Space F (r*u) r {z} →L[ℝ] ℝ}

def child (w : ↥(zone m t) → A) : Space F (r*u) r {z} :=
  plate g l z η (b.build η h.fit.one (W ∘ w))

def row (a : A) : Space F (r*u) r {z} :=
  ∑ w, (K (Gap.Array.pad (zone m t) pad w)).mass a • child g l h z b W w

theorem settled (hT : Reading η o O T') (hO : Separation F (r*u) r {z} O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hw : Stationary h b W pad K o) (a : A) :
    T' (row g l h z b W pad K a) = T' (plate g l z η (W a)) := by
  let O' := Placement.translate (-(r • embed z)) O
  have he : Symmetry.Cube.Cover F (r*u) O' := hO.recenter (mem_singleton_self z)
  rw [hT.at_parent hi hO h ((Raise.narrow g).trans g.room),row,map_sum,
    plate_read g l h z o he hi,← hw _ (outside l he),Gap.Array.sum_extend]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul,smul_eq_mul,child,plate_read g l h z o he hi,mul_comm]
  rfl

theorem equivalent (hT : Reading η o O T)
    (hO : Separation F (r*(1/2+δ)) r {z} O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (a : A) :
    T (includeSite g z (row g l h z b W pad K a)) =
      T (stock g l z d W pad K t η a) := by
  rw [hT.at_parent hi hO h g.room]
  have he := hO.recenter (mem_singleton_self z)
  rw [stock,Parent.Narrow.free_read g l z h o b d W pad _ he hi,
    row,map_sum,map_sum,Gap.Array.sum_extend]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,child,include_plate g l h z,
    Parent.Narrow.restored l h o hi he,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary
end
