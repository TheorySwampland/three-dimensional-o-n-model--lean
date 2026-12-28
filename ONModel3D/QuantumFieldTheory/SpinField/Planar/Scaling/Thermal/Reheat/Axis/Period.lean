module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Hankel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Countably many two-mesh comparisons suffice. The indicated
realizations need not be the same at different log steps. Positive
periods tending to zero give every real period by continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory
open Critical.Interaction (Scales)
open Length (Band)
open scoped Topology

def multiplier (s : ℝ) (hs : 0 < s) (Δ : ℝ) (w : Spacing) : Spacing :=
  ⟨s ^ Δ * w.val,mul_pos (Real.rpow_pos_of_pos hs _) w.property⟩

def Balance (S : LatticeFamily) (P : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∃ t : ℕ → Spacing, Vanishing t ∧ ∀ i,
    let s := Real.exp (t i).val
    let hs := Real.exp_pos (t i).val
    ∃ (b : ℕ → Band) (a z : ℕ → Spacing), Realization S b a z P ∧
      Match S b a z (zoomMesh s hs ∘ a) (multiplier s hs Δ ∘ z)

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C Δ : ℝ} {t : ℕ → Spacing}

theorem fixed (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hP : P ∈ family S) (ht : Vanishing t)
    (hf : ∀ i, action (t i).val P = P) (s : ℝ) : action s P = P := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hmul (i k : ℕ) : action ((t i).val * k) P = P := by
    induction k with
    | zero => simpa using hg.action_zero hη hc hS hP
    | succ k ih => rw [Nat.cast_succ,mul_add,mul_one,hg.action_add hη hc hC hS hP,hf,ih]
  have hpos (x : ℝ) (hx : 0 ≤ x) : action x P = P := by
    have hm := hg.moving_action hη hc hC hS (Y := fun _ => P)
      (fun _ => hP) tendsto_const_nhds (step ht hx)
    exact tendsto_nhds_unique hm (tendsto_const_nhds.congr fun i => (hmul i _).symm)
  rcases le_total 0 s with hs | hs
  · exact hpos s hs
  have he := hg.action_add hη hc hC hS hP s (-s)
  rw [add_neg_cancel,hg.action_zero hη hc hS hP,hpos (-s) (neg_nonneg.mpr hs)] at he
  exact he.symm

theorem Balance.scales (a : Balance S P Δ) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hP : P ∈ family S)
    (hp : ∀ r > (0:ℝ), profile P r = r ^ (-2*Δ)) : Scales P Δ := by
  obtain ⟨t,ht,h⟩ := a
  have he : axisDimension P = Δ := by
    rw [axisDimension,hp _ (Real.exp_pos _),Real.log_rpow (Real.exp_pos _),Real.log_exp]
    ring
  refine he ▸ hg.scales_of_fixed hη hc hC hS hP (fixed hS hg hη hc hC hP ht (fun i => ?_))
  obtain ⟨b,a,z,h₁,h₂⟩ := h i
  let s := Real.exp (t i).val
  have hs : 0 < s := Real.exp_pos _
  have hpos := (hg.orbit hη hc hC hS hP).strict.positive _ hs
  have hu : (fun j => zoomUnit (z j) hpos) = multiplier s hs Δ ∘ z := by
    funext j
    apply Subtype.ext
    change (Real.sqrt (profile P s))⁻¹ * _ = s ^ Δ * _
    rw [hp _ hs,Real.sqrt_eq_rpow,← Real.rpow_mul hs.le,← Real.rpow_neg hs.le]
    congr 2
    ring
  have h₃ := h₁.dilate hS hg hη hc hs hpos
  rw [hu] at h₃
  exact ((h₂.evenTests h₁ h₃).eq hS h₁ h₃).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
