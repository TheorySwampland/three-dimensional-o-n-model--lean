module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cost

/-! A common magnetic unit bounds the gap integral and hence the full chart load on a compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point Config radius)
open Joint.Detect (tiny)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {n : ℕ} {S : Set (Config 2 n)}

open Volume (unitVolume)

theorem compact_gaps (B : ℝ) (a : Fin n → Fin 2) (d : Spacing) (hS : IsCompact S) :
    ∃ C : ℝ, ∀ x ∈ S,
      gaps (tiny (raw a x) d).2 (breadth B (tiny (raw a x) d).2) ≤ C := by
  obtain ⟨D,hD,h⟩ := common_radius d hS
  have hp : 0 < D := d.property.trans_le hD
  let ε := d.val / D
  have he : 0 < ε := div_pos d.property hp
  refine ⟨unitVolume * Real.log (D/D) +
    2 * (Fintype.card (Fin n) * (unitVolume * (Real.log (ε⁻¹) + 3))),?_⟩
  intro x hx
  have hb := breadth_le (B := B) (x := (tiny (raw a x) d).2) hp.le
    (fun _ => hD) (h x hx).2
  change Volume.omega x (fun _ => d.val) _ ≤ _
  refine (omega_mono (fun _ => d.property) hb).trans
    (omega_two x (fun _ => d.val) 0 hp le_rfl le_rfl he (div_le_one_of_le₀ hD hp.le) ?_)
  intro i
  exact Or.inl ⟨(h x hx).1 i,(div_mul_cancel₀ _ hp.ne').le⟩

theorem compact_load (F : Frame κ) (u : Wide) (a : Fin n → Fin 2) (d : Spacing)
    (hS : IsCompact S) :
    ∃ C : ℝ, ∀ x ∈ S, load F.ratio.val F.cost u.val (tiny (raw a x) d) ≤ C := by
  obtain ⟨C,hC⟩ := compact_gaps F.ratio.val a d hS
  refine ⟨F.cost^n * Real.exp (u.val * (1 + Fintype.card (Fin n) + (0:ℝ) +
    gapRate F.ratio.val * C)),?_⟩
  intro x hx
  have hc : count (tiny (raw a x) d).2 = 0 := Finset.sum_eq_zero fun _ _ => rfl
  rw [load,hc,pow_zero,mul_one,expense,hc,Nat.cast_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ u.nonneg)) (pow_nonneg F.cost_pos.le _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC x hx) (gapRate_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
