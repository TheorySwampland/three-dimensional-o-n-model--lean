module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Continuous.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Continuous.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Continuous.Reading

/-! Uniformly controlled chart entries transfer spatial continuity from each finite sample to the real magnetic kernel on any compact separated family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open QFTInfra.Foundation (Config)
open Joint.Detect (tiny)
open Filter Module
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {n : ℕ} {S : Set (Config 2 n)} {z : Fin r → ℝ}

theorem compact (ht : Tested a.drift (F.put o η.width ∘ y.x) z)
    (ho : ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w → Plain w →
      Mark.datum o η y.x w z = y.standard w z)
    (hn : n ≠ 0) (c : Fin n → Fin 2) (hS : IsCompact S)
    (hi : ∀ x ∈ S, Function.Injective x) :
    ContinuousOn (y.kernel z n c) S := by
  obtain ⟨d,hd⟩ := common_unit F c hS hi
  obtain ⟨B,hB⟩ := compact_load F η c d hS
  let L := fun x => reading F η (tiny (raw c x) d)
  have hu := (Slot.put_analytic o η (y.x 0)).comp y.analytic
  have hb (x) (hx : x ∈ S) (v : F.Tables) : ‖L x v‖ ≤ B * ‖v‖ :=
    (bound _ v).trans (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))
  have hc : ContinuousOn (fun x => L x (F.put o η.width (y.x z))) S := by
    apply transfer hu ht L hb
    intro M μ
    refine (coordinate u M μ c d hi).congr ?_
    intro x hx
    change μ (Germ.sample a.drift M (L x ∘ (F.put o η.width ∘ y.x))) =
      μ (Mark.moment (u.jet M) (tiny (raw c x) d))
    unfold L
    rw [chart y.x c d hn,y.plain M _ (hd x hx).1 (hd x hx).2 (fun _ => rfl)]
  let b := (d.val ^ y.exponent z) ^ n
  have hp : 0 < b := pow_pos (Real.rpow_pos_of_pos d.property _) _
  refine (hc.div_const b).congr fun x hx => ?_
  change _ = (L x ∘ (F.put o η.width ∘ y.x)) z / b
  unfold L
  rw [chart y.x c d hn,ho _ (hd x hx).1 (hd x hx).2 (fun _ => rfl),standard]
  simp only [kernel,ite_eq_left (hi x hx)]
  change _ = ((∏ _j : Fin n, (d.val / (1:ℝ)) ^ y.exponent z) *
    Mark.moment (y.lifted z) (raw c x)) / b
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_one]
  exact (mul_div_cancel_left₀ _ hp.ne').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity
end
