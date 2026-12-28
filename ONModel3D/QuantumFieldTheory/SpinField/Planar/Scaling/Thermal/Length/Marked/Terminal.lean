module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit

/-! The central marked law alone supplies the realized field and
strict quartet. Prices are used only along the two return filters.
The reflected square is needed only along the inward one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Collision Filter NonGaussian QFTInfra.Foundation QFTInfra.WightmanAxiom
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle Priced reading unitReading change)
open IntegerCharge.Growth.Return (Visits)
open IntegerCharge.Growth.Price (Shape envelope)
open Return (Schedule Family normalized Path Snapshot SelectedAt SampleAt BoxBound
  ReturnsWith Control Realized gauge)
open Reheat (profile)
open scoped Topology

variable {D ε : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2} {E : Set ℕ}
    {P : FieldLaw 2} {q : Cycle} {U : Tail} {S : LatticeFamily}
    {ν : Path} {z : UnitFn} {d : Spacing}

private theorem strict (h : InWindow D P) (hneg : fourthCumulant P first (fun _ => plateau) < 0)
    (hp : 0 < profile P 1) : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest,
      IsQuartet f → fourthCumulant (normalized P) e f < 0 := by
  intro e he f hf
  rw [normalized,fourthCumulant_map_smul]
  exact mul_neg_of_pos_of_neg (by positivity) (h.strict_quartet hneg e he f hf)

def Prices (P : FieldLaw 2) (L : Filter ℝ) : Prop :=
  ∀ B > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ r in L,
    envelope (profile P) r ≤ C * profile P (B*r)

theorem Prices.priced {L : Filter ℝ} (h : Prices P L) (hs : Shape (profile P))
    (hp : ∀ᶠ r in L, 0 < r) (U : Tail) (d : Spacing) : Priced (gauge U d hs) L := by
  intro B hB
  obtain ⟨C,_,hC⟩ := h B hB
  refine ⟨max C 256,le_max_right _ _,?_⟩
  filter_upwards [hp,hC] with r hr he
  change d.val^2 * envelope (profile P) r ≤ max C 256 * (d.val^2 * profile P (B*r))
  rw [mul_left_comm (max C 256)]
  exact mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs.pos (mul_pos hB hr)).le))
    (sq_nonneg _)

/-- Raw estimates in the law's own unit may be evaluated on a
sparse tail unrelated to the return indices. -/
theorem calibrate (h : InWindow D P) (hs : Shape (profile P)) (hp : 0 < profile P 1)
    (he : d.val = (Real.sqrt (profile P 1))⁻¹)
    (hr : Realized ν S z (change d P) U) (hc : Control ν z (gauge U d hs)) :
    SampleAt ν S z (normalized P) (gauge U d hs) U ∧
      (gauge U d hs).radial = (fun r => (profile P 1)⁻¹ * profile P r) := by
  let Γ := gauge U d hs
  have hg : Γ.radial = (fun r => (profile P 1)⁻¹ * profile P r) := by
    funext r
    change d.val^2 * profile P r = _
    rw [he,inv_pow,Real.sq_sqrt hp.le]
  have hnorm : change d P = normalized P := by
    unfold change normalized
    rw [he]
  have hu : (U.val : Filter ℕ) ≤ Γ.net := le_rfl
  have hv : Snapshot ν S z (normalized P) U := by
    rw [← hnorm]
    obtain ⟨M,W,hM⟩ := h.reconstructs
    exact ⟨hr.toSeparatedBound,hr.raw,hr.limit,⟨_,_,reconstructs_smul hM d⟩,
      h.regularLaw_scaled d.property⟩
  have hfirst : unitReading (normalized P) 1 = 1 := by
    have ht : Interaction.radius (0-Pole.tip) = 1 := by
      rw [zero_sub]
      simp [Interaction.radius,Pole.tip_coord]
    change reading (normalized P) 1 0 Pole.tip = _
    rw [← hv.pair hc hu Pole.tip_ne_zero.symm]
    change Γ.radial (Interaction.radius (0-Pole.tip)) = _
    rw [ht,hg]
    exact inv_mul_cancel₀ hp.ne'
  exact ⟨⟨hv,hc,hu,fun {_ _} => hv.pair hc hu,hfirst⟩,hg⟩

theorem Square.contradiction (h : Square s E ε) (hε : 0 < ε)
    (hF : Family s F) (he : Visits E q)
    (hneg : fourthCumulant (F q.main) first (fun _ => plateau) < 0)
    (hs : Shape (profile (F q.main)))
    (hp : Prices (F q.main) (q.radial : Filter ℝ) ∧ Prices (F q.main) q.far)
    (hd : Tendsto (profile (F q.main)) atTop (𝓝 0))
    (hr : ∀ d : Spacing, ∃ (ν : Path) (z : UnitFn) (U : Tail),
      Realized ν S z (change d (F q.main)) U ∧
      Control ν z (gauge U d hs) ∧ BoxBound ν z (gauge U d hs))
    (hw : ∀ {ν : Path} {z : UnitFn} {U : Tail},
      Snapshot ν S z (normalized (F q.main)) U →
      let P := F q.main
      let g := fun r => (profile P 1)⁻¹ * profile P r
      ReturnsWith U ν z (normalized P) g (q.radial : Filter ℝ) ∧
        ReturnsWith U ν z (normalized P) g q.far) : False := by
  let P := F q.main
  have hi : 0 < profile P 1 := hs.pos zero_lt_one
  let d : Spacing := ⟨(Real.sqrt (profile P 1))⁻¹,inv_pos.mpr (Real.sqrt_pos.mpr hi)⟩
  obtain ⟨ν,z,U,hreal,hc,hbox⟩ := hr d
  have hP := (hF.origin q.main).inWindow
  obtain ⟨hsamp,hg⟩ := calibrate hP hs hi (d := d) rfl hreal hc
  have hboth := hw hsamp.toSnapshot
  dsimp only at hboth
  rw [← hg] at hboth
  have hfar := (eventually_gt_atTop 0).filter_mono q.far_le
  have hd' : Tendsto (gauge U d hs).radial atTop (𝓝 0) := by
    have hh := hd.const_mul (d.val^2)
    rw [mul_zero] at hh
    exact hh
  have hsel : SelectedAt ν S z (normalized P) (gauge U d hs) {q with main := U} :=
    ⟨hsamp,strict hP hneg hi,hboth.1,hboth.2,hp.1.priced hs q.radial_pos U d,
      hp.2.priced hs hfar U d,hd'⟩
  exact (h.second hε hF he hi hsamp.toSnapshot).ne' (hsel.zero_two hbox)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
