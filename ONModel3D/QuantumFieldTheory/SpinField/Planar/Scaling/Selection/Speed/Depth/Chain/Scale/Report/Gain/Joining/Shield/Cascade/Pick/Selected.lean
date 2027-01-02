module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick.Rings
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Estimate

/-! After reindexing, the previous estimate may be applied on any finite subset of positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick

open Critical MeasureTheory Finset
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open Radial.Magnetic.Word.Restore.Product (Position Spot Wide reach reach_pos reach_le)
open scoped Classical

local notation "Φ" => Field 2

variable {I : Type} {d : I → ℕ} {S : Finset (Position d)} {t : ℝ}
    {p : I → Spot} {R : Position d → Spacing} {f : Position d → Φ → ℝ}

open Real (exp)
open NonGaussian Letter.Packet.Field

variable {Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)} {D ε : ℝ}

def Allowed (μ : FieldLaw 2) (t D ε : ℝ) :=
  ∀ {I : Type} {d : I → ℕ} {p : I → Spot} {R : Position d → Spacing}
    {S : Finset (Position d)} {f : Position d → Φ → ℝ},
    Sweep t p R S f → Wide p →
    (∀ z ∈ S, (∫ ω, f z ω ∂μ.toMeasure) ≤ exp (-(t^ε))) →
    (∫ ω, ∏ z ∈ S, f z (Annulus.move (p z.1).x ω) ∂μ.toMeasure) ≤ t ^ (-(D*(S.card:ℝ)))

theorem Sweep.enumerate (h : Sweep t p R S f) (hw : Wide p)
    (hjoint : ∀ {m : ℕ} {a : Fin m → Strip t} {x : Fin m → Point 2},
      (Pairwise fun i j => 30 * (((a i).radius ((a i).count-1)).val +
      ((a j).radius ((a j).count-1)).val) < Critical.Interaction.radius (x i-x j)) →
      Nonempty (Joint ν Q a (∫ ω, ∏ i, history (a i).test ((a i).count-1)
        (Annulus.move (x i) ω) ∂Q.toMeasure)))
    (he : ∀ {m : ℕ} {a : Fin m → Strip t} {value : ℝ}, Joint ν Q a value →
      (∀ i, Rare Q (a i) (exp (-(t^ε)))) → value ≤ t ^ (-(D*((∑ i,(a i).count:ℕ):ℝ))))
    (hf : ∀ z ∈ S, (∫ ω, f z ω ∂Q.toMeasure) ≤ exp (-(t^ε))) :
    (∫ ω, ∏ z ∈ S, f z (Annulus.move (p z.1).x ω) ∂Q.toMeasure) ≤ t ^ (-(D*(S.card:ℝ))) := by
  let e := (Fintype.equivFin ↥(active S)).symm
  let v := h.series ∘ e
  let x := fun i => (p (e i).val).x
  obtain ⟨h₀⟩ := hjoint (a := v) (x := x) (fun _ _ hij =>
    h.separated hw (fun heq => hij (e.injective heq)))
  have hp := he h₀ (fun i => h.few hf (e i))
  have hc : (∑ i, (v i).count) = S.card :=
    (Fintype.sum_equiv e _ (fun i => (row S i.val).card) (fun _ => rfl)).trans (count S)
  rw [hc] at hp
  refine Eq.trans_le (integral_congr_ae (.of_forall fun ω => ?_)) hp
  exact (h.product ω).symm.trans
    (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Pick
end
