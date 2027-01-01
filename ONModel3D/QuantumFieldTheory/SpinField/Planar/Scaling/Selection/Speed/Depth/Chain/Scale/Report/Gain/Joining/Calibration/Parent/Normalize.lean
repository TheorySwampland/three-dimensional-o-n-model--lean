module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Canonical.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Strong

/-! Center, normalize and remove enumeration dependence before
using the branch correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow
open Slot (Mass Room)
open Letter.Period.Magnetic
open Precision.Activity (size residue)
open UniqueCFT.Report (Law)
open Symmetry.Canonical (fix contract identical)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u v r δ H γ : ℝ} {η : Wide} {m : ℕ}
    (l : Length F u r δ) (h : Room F u η γ)

def normalize : Mass F (r*(1/2+δ)) →L[ℝ] Mass F u :=
  fix.comp (l.up.move η h.fit.one (by
    have hp := l.positive
    have hδ := l.slack
    have ht := l.room
    have hu := l.broad.le
    have hh : 1 ≤ F.ratio.val^l.index := one_le_pow₀ F.ratio_ge
    exact lt_of_le_of_lt ((le_mul_of_one_le_left (by positivity) hh).trans (ht.trans_le hu)) h.upper))

theorem normalize_norm : ‖normalize l h‖ ≤ l.up.cost η :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) Symmetry.Canonical.contract).trans (l.up.norm_move _ _ _))

def inputs (m : ℕ) (d : Entries A F (r*(1/2+δ)) r) (z : Site) : Children A (Mass F u) m :=
  fun i a => normalize l h (cell d (address z i) a)

theorem normalized {x y : Mass F (r*(1/2+δ))} (g : Group3)
    (hv : Turn.Same η (Symmetry.Cube.action g x) y) :
    Symmetry.Cube.action g (normalize l h x) = normalize l h y := by
  rw [normalize,Symmetry.Cube.action,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ← Symmetry.Canonical.push η h.fit.one,Zoom.push]
  exact identical h.fit.one (l.up.same η h.fit.one _ hv)

variable [Fintype A] (d : Entries A F (r*(1/2+δ)) r) (z : Site)

theorem input_bound {D : Finset (Finset Site)} {q : ℝ}
    (ho : Precision.Fast.On q D d H) (ht : 0 ≤ H)
    (hz : ∀ x, {x} ∉ D → d {x} = 0) (i : ↥(box m)) :
    size (inputs l h m d z i) ≤ l.up.cost η * H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (child_bound d z ho ht hz i)
    (zero_le_one.trans (l.up.cost_one η)))
  unfold size
  rw [mul_sum]
  exact sum_le_sum fun a _ => (normalize l h).le_of_opNorm_le (normalize_norm l h) _

theorem based (p : Law A) :
    Symmetry.based p (inputs l h m d z) = inputs l h m (marked d p) z := by
  funext i a
  change residue p (inputs l h m d z i) a = _
  simp only [inputs,marked_cell,residue,map_sub,map_smul,map_sum]

omit [Fintype A] in
theorem fixed_input {β : Group3 →* Equiv.Perm A} (x : Site)
    (hf : Symmetry.Spatial.Strong β η (cell d x))
    (hs : ∀ i : ↥(box m), cell d (address z i) = cell d x) :
    Symmetry.Fixed β Symmetry.Cube.action (inputs l h m d z) := by
  intro g
  funext i a
  rw [Symmetry.move,Symmetry.letter_apply]
  simp only [inputs,hs]
  exact normalized l h g (hf g a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
