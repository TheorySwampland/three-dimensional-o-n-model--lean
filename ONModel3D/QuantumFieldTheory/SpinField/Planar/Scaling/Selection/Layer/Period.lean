module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Rank
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! The stationary value of the period defect vanishes by cancellation of the actual response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w ε : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {M : V → G →L[ℝ] G} {C : V → G →L[ℝ] V}
    {t : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}
    {c : FormalMultilinearSeries ℝ V (G →L[ℝ] V)}
    {R : Family ℕ X (X →L[ℝ] G)} {d : ℕ → X}

open Move Secant

private theorem origin_bound (hR : BoundedCoeff l R) :
    (fun n => ‖origin (R n)‖) =O[l] fun _ => (1 : ℝ) := by
  simpa only [pow_zero] using! (hR.term_le 0 (fun _ => (0:X))).norm_left

private theorem sandwich {B : Family ℕ X (G →L[ℝ] X)}
    (hB : BoundedCoeff l B) (hR : BoundedCoeff l R)
    (h₀ : Tendsto (fun n => origin (derivative u n)) l (𝓝 0)) :
    Tendsto (fun n => origin (((R ⋄ derivative u) ⋄ B) n)) l (𝓝 0) := by
  let y := fun n => ‖origin (derivative u n)‖
  have hy : Tendsto y l (𝓝 0) := by simpa only [norm_zero] using h₀.norm
  have hb : (fun n => ‖origin (B n)‖) =O[l] fun _ => (1 : ℝ) := by
    simpa only [pow_zero] using! (hB.term_le 0 (fun _ => (0:X))).norm_left
  have ht := ((origin_bound hR).mul (isBigO_refl y l)).mul hb
  simp only [one_mul,mul_one] at ht
  refine IsBigO.trans_tendsto ((IsBigO.of_norm_le (fun n => ?_)).trans ht) hy
  rw [origin_chain,origin_chain]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ G] [l.NeBot]

/-- At the stationary base, the one-period map is the identity. This follows from
flatness of the actual letter step after cancelling the physical response. -/
theorem period_zero (ho : Observations l b F w h S.Z read channel raw u)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hw : PositiveScale l w)
    (hm : HasFPowerSeriesAt M m (S.Z 0))
    (hdim : finrank ℝ X = finrank ℝ G) (hR : BoundedCoeff l R)
    (hi : Nondegenerate l R)
    (hL : Modulo l w u (R ⋄ (identity ℕ X X + derivative u))
      ((identity ℕ X G + atTable m (S.Z 0) raw) ⋄ R)) :
    M (S.Z 0) = 0 := by
  obtain ⟨B,hB,hid⟩ := hi.right hdim hR
  let L := atTable m (S.Z 0) raw
  have he : Modulo l w u L ((R ⋄ derivative u) ⋄ B) :=
    (((chain_assoc L R B).trans (hid.before L)).symm.modulo u).trans
      (hL.symm.remove_identity.before hB)
  have hd₀ : Tendsto (fun n => origin (derivative u n)) l (𝓝 0) := by
    apply Series.operator_limit
    intro x
    simp only [derivative,origin_deriv,_root_.zero_apply]
    exact ho.drift.flat hz hd x 1 le_rfl
  have hl : Tendsto (fun n => origin (L n)) l (𝓝 0) := by
    have ha := he.origin_limit (hw.pos.mono fun _ h => h.le) hw.zero
      (ho.drift.flat hz hd 0 0 (Nat.zero_le _))
    simpa only [sub_add_cancel,zero_add] using! ha.add (sandwich hB hR hd₀)
  have ht := (ho.finite.first hz hd hZ 0).1
  exact tendsto_nhds_unique (hm.analyticAt.continuousAt.tendsto.comp ht)
    (hl.congr' (origin_field hm ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
