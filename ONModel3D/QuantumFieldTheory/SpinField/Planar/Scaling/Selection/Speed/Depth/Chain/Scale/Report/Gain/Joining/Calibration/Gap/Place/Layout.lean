module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Fan

/-! Put the root and the selected batch into the next local cube.
The terminal cube uses the parent center. Every other cube stays at
the distinguished site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Report (tile Grading)

variable {κ : Type} {F : Frame κ} {m M N n a c : ℕ} {u : ℝ}
    (Y : Fan F m M N n u) {s : Finset (Fin n)}

def center (c : ℕ) (i : Fin n) : Point 2 :=
  (tile F m c).val⁻¹ • (Y.x i - Y.origin c)

def ratio (a c : ℕ) (i : Fin n) : Spacing :=
  ⟨(tile F m (Y.level a i)).val / (tile F m c).val,
    div_pos (tile _ _ _).property (tile _ _ _).property⟩

theorem lattice (a c : ℕ) (i : Fin n) : ∃ q : ℤ, (Y.ratio a c i).val = F.period^q := by
  obtain ⟨p,hp⟩ := Y.grading.tuned (Y.level a i)
  obtain ⟨q,hq⟩ := Y.grading.tuned c
  refine ⟨p-q,?_⟩
  rw [zpow_sub₀ F.period_pos.ne',← hp,← hq]
  rfl

theorem add_ratio (a c : ℕ) (i : Fin n) :
    ‖Y.center c i‖ + (Y.ratio a c i).val*u =
      (tile F m c).val⁻¹ * (‖Y.x i - Y.origin c‖ + (tile F m (Y.level a i)).val*u) := by
  rw [center,norm_smul_of_nonneg (inv_pos.mpr (tile F m c).property).le]
  change _ + (tile F m (Y.level a i)).val / (tile F m c).val*u = _
  ring

theorem gap (a c : ℕ) (i j : Fin n)
    (h : (tile F m (Y.level a i)).val*u +
      (tile F m (Y.level a j)).val*u ≤ ‖Y.x i-Y.x j‖) :
    (Y.ratio a c i).val*u + (Y.ratio a c j).val*u ≤ ‖Y.center c i - Y.center c j‖ := by
  have hc := (tile F m c).property
  rw [center,center,← smul_sub,sub_sub_sub_cancel_right,norm_smul_of_nonneg (inv_pos.mpr hc).le]
  change (tile F m (Y.level a i)).val / (tile F m c).val*u +
    (tile F m (Y.level a j)).val / (tile F m c).val*u ≤ _
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le)

def index (Y : Fan F m M N n u) (s : Finset (Fin n)) (i : Fin (insert Y.k s).card) :=
  ((insert Y.k s).equivFin.symm i).val

theorem index_mem (s : Finset (Fin n)) (i : Fin (insert Y.k s).card) :
    Y.index s i ∈ insert Y.k s := ((insert Y.k s).equivFin.symm i).property

theorem index_injective (s : Finset (Fin n)) : Function.Injective (Y.index s) :=
  Subtype.val_injective.comp (insert Y.k s).equivFin.symm.injective

def layout (hs : Span Y.bin M N a c s) (hk : Y.k ∉ s) (ha : a ≤ M) :
    Layout F u u (insert Y.k s).card where
  center i := Y.center c (Y.index s i)
  scale i := Y.ratio a c (Y.index s i)
  small i := (div_le_one (tile F m c).property).mpr (Y.fitted hs hk ha _ (Y.index_mem s i))
  period i := Y.lattice a c _
  inside i := by
    rw [Y.add_ratio,inv_mul_le_iff₀ (tile F m c).property]
    exact Y.contained hs hk ha _ (Y.index_mem s i)
  apart i j h := Y.gap a c _ _ (Y.apart hs _ _ (Y.index_mem s i) (Y.index_mem s j)
    ((Y.index_injective s).ne h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end
