module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exponent

/-! Read a local observable at the radius of its support and enlarge the
sphere without imposing a lattice origin on the underlying law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Heat

open Letter.Packet
open Letter.Packet.Field.Annulus (Local Prediction Track within beyond band fraction shrink shrink_eq shrink_small
  fraction_unit double double_small shrink_double pair_ae)
open Stress.Insertion.Radial (Band UnitRadius flow flow_one flow_mul flow_symm band_invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)


variable {G : Reference.Source} {r R t : Spacing} {α : ℝ}
    {X Y : Field 2 → ℝ} {m : ℕ}

def vector (hg : Reference.Generates G Q) (h : Local r X) : Inner Q 0 r :=
  ⟨(h.mem Q 2).toLp X,region_le (products hg) 0 r
    (fun _ hy => by rw [sub_zero]; exact hy) (support_lp hg _ h.inside)⟩

theorem represents (hg : Reference.Generates G Q) (h : Local r X) :
    (vector hg h).val =ᵐ[Q.toMeasure] X := (h.mem _ 2).coeFn_toLp

def read (s : Data Q K Δ) (hg : Reference.Generates G Q) (h : Local r X) : Hall K Δ :=
  inward s 0 r (vector hg h)

theorem read_norm (s : Data Q K Δ) (hg : Reference.Generates G Q) (h : Local r X) :
    ‖read s hg h‖ ≤ lpNorm X 2 Q.toMeasure :=
  (inward_norm s 0 r (vector hg h)).trans_eq (Lp.norm_toLp X (h.mem Q 2))

theorem enlarge (s : Data Q K Δ) (hg : Reference.Generates G Q) (h : Local r X)
    (hr : r.val = R.val * t.val) (ht : t.val ≤ 1) :
    let hr' : r.val ≤ R.val := by rw [hr]; exact mul_le_of_le_one_right R.property.le ht
    read s hg (h.enlarge hr') = flow (magneticExtension K) Δ t.val (read s hg h) :=
  nested s 0 hr ht (vector hg h)

def High (s : Data Q K Δ) (hg : Reference.Generates G Q) (h : Local r X) (α : ℝ) : Prop :=
  read s hg h ∈ (Band (magneticExtension K) Δ α)ᗮ

def Fades (s : Data Q K Δ) (hg : Reference.Generates G Q) (h : Local r X) (α : ℝ) : Prop :=
  ∀ u, UnitRadius u →
    ‖flow (magneticExtension K) Δ u (read s hg h)‖ ≤ u^α * lpNorm X 2 Q.toMeasure

variable {s : Data Q K Δ} {hg : Reference.Generates G Q} {h : Local r X}

theorem High.fades (hh : High s hg h α) (ha : 0 ≤ α) : Fades s hg h α :=
  fun _ hu => (Multiple.Expansion.orthogonal_decay s.conformal s.bounded ha hu hh).trans
    (mul_le_mul_of_nonneg_left (read_norm s hg h) (Real.rpow_nonneg hu.1.le _))

theorem High.enlarge (hh : High s hg h α) (hr : r.val ≤ R.val) :
    High s hg (h.enlarge hr) α := by
  let t : Spacing := ⟨r.val / R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have hd : r.val = R.val * t.val := (mul_div_cancel₀ _ R.property.ne').symm
  unfold High
  rw [Heat.enlarge s hg h hd ht.2]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  rw [← flow_symm s.conformal s.bounded ht]
  exact (Submodule.mem_orthogonal _ _).mp hh _ (band_invariant s.conformal s.bounded ht α z hz)

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
