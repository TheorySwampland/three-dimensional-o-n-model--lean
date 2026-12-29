module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay

/-! A fixed positive gap above energy three improves the L²
cost of every annular projection. The projected observable still
has zero low-energy reading at the outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory QFTInfra.Foundation Stress
open Recovery.Strong.Magnetic (info)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Band UnitRadius flow flow_symm band_gap band_invariant)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ α : ℝ} {X Y : Field 2 → ℝ} {r R t : Spacing}

def High (s : Radial.System Q Δ) (h : Local r X) : Prop :=
  h.read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ 3)ᗮ

def Gap (_s : Radial.System Q Δ) (α : ℝ) : Prop :=
  3 < α ∧ Band (magneticExtension (normalizedKernel Q)) Δ α =
    Band (magneticExtension (normalizedKernel Q)) Δ 3

theorem gap (s : Radial.System Q Δ) : ∃ α, Gap s α := by
  obtain ⟨α,ha,_,he⟩ := band_gap s.geometry.conformal s.geometry.bounded
    (by norm_num : (3:ℝ) < 4) (s.finite 4)
  exact ⟨α,ha,he⟩

variable {s : Radial.System Q Δ} {h : Local r X}

theorem High.enlarge (hh : High s h) (hr : r.val ≤ R.val) :
    High s (h.enlarge hr) := by
  let t : Spacing := ⟨r.val / R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val :=
    ⟨t.property,(div_le_one R.property).mpr hr⟩
  have hd : r.val = R.val * t.val := (mul_div_cancel₀ _ R.property.ne').symm
  unfold High
  rw [h.nested s hd ht.2]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  rw [← flow_symm s.geometry.conformal s.geometry.bounded ht]
  exact (Submodule.mem_orthogonal _ _).mp hh _ (band_invariant s.geometry.conformal
    s.geometry.bounded ht 3 z hz)

theorem High.predict (hh : High s h)
    (hs : Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (hr : r.val ≤ R.val) (hy : Prediction (normalizedLaw Q) R X Y) :
    High s hy.local := by
  unfold High
  rw [hy.read s hs (h.enlarge hr)]
  exact hh.enlarge hr

theorem Prediction.inner_self (hx : Local r X) (s : Radial.System Q Δ)
    (hy : Prediction (normalizedLaw Q) R X Y) :
    ⟪(hx.vector s).val,(hy.local.vector s).val⟫ = ‖(hy.local.vector s).val‖ ^ 2 := by
  let μ := (normalizedLaw Q).toMeasure
  let x := (hx.vector s).val
  let y := (hy.local.vector s).val
  let M := info (band 0 R.val)
  have hm := Recovery.Strong.Magnetic.info_le (band 0 R.val)
  have he : (condExpL2 ℝ ℝ hm x : Lp ℝ 2 μ) = y := by
    apply Lp.ext
    exact ((hx.mem _ 2).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm).trans
      (hy.value.symm.trans (hy.local.represents s).symm)
  have hv : AEStronglyMeasurable[M] y μ :=
    hy.annular.aestronglyMeasurable.congr (hy.local.represents s).symm
  have hp := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm x y hv
  rw [he,real_inner_self_eq_norm_sq] at hp
  exact hp.symm

theorem quadratic (hg : Gap s α) (hh : High s h) (hy : Prediction (normalizedLaw Q) R X Y)
    (hr : r.val = R.val/2 * t.val) (ht : t.val ≤ 1) :
    lpNorm Y 2 (normalizedLaw Q).toMeasure ≤
      t.val ^ α * lpNorm X 2 (normalizedLaw Q).toMeasure := by
  let d : Spacing := ⟨R.val/2,half_pos R.property⟩
  let P := h.vector s
  let F := (hy.local.vector s).val
  have ho : F ∈ Radial.exterior s 0 d :=
    outer s (U := band 0 R.val) (fun _ hu => hu.1) (hy.local.mem _ 2) hy.annular
  have hd := Radial.crossed s 0 (R := d) hr ht P ⟨F,ho⟩
  have hn : ‖flow (magneticExtension (normalizedKernel Q)) Δ t.val (h.read s)‖ ≤
      t.val^α * ‖P‖ := by
    refine (Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded
      ((by norm_num : (0:ℝ) ≤ 3).trans hg.1.le) ⟨t.property,ht⟩ ?_).trans
        (mul_le_mul_of_nonneg_left (Radial.inward_norm s 0 r P)
          (Real.rpow_nonneg t.property.le _))
    rw [hg.2]
    exact hh
  have he : ‖F‖ ^ 2 ≤ (t.val ^ α * ‖P‖) * ‖F‖ := by
    refine (hy.inner_self h s).symm.le.trans (hd.le.trans ?_)
    refine (real_inner_le_norm _ _).trans ?_
    exact mul_le_mul hn (Radial.outward_norm s 0 d ⟨F,ho⟩) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg t.property.le _) (norm_nonneg _))
  have hl : ‖F‖ ≤ t.val ^ α * ‖P‖ := by
    rcases (norm_nonneg F).eq_or_lt with he'|hp
    · rw [← he']
      exact mul_nonneg (Real.rpow_nonneg t.property.le _) (norm_nonneg _)
    rw [sq] at he
    exact le_of_mul_le_mul_right he hp
  change ‖(hy.local.vector s).val‖ ≤ t.val ^ α * ‖(h.vector s).val‖ at hl
  simpa only [Local.vector,Lp.norm_toLp,lpNorm] using hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
