module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase

/-! Keep the original exterior comparison up to one formal scalar. Its value may change at each ring and drops out against the centered insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Filter Finset Real WordJet PowerSeries TreeJet
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open TreeJet.Scalar (slice)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site}
    {r δ η θ M K D : ℝ} {k : ℕ} {f : I → Direction}

variable {U V : Set Site} {X : (↥S → A) → Direction}
    {c e a c' e' a' : ℝ}

theorem constant (Q : Model (↥S → A)) (R : Kernel (↥S → A) I)
    (U : Set Site) (k : ℕ) (r : ℝ) (v : Direction) :
    Prediction Q k r U R (fun _ => v) (fun _ => v) (testNorm k r v) 0 := by
  have he : TreeJet.report R (fun _ => v) = fun _ => v := by
    funext y
    rw [TreeJet.report,← sum_mul,← map_sum,R.total,map_one,one_mul]
  refine ⟨?_,fun _ => le_rfl⟩
  rw [he]
  exact Pair.refl (Guard.constant k r U v)

theorem trim_prediction {v : Direction}
    (g : Prediction Q k r U R (X - fun _ => v) f c e) :
    Prediction Q k r U R (X - fun _ => v + Q.mean R f) (trim Q R f) (2*c) e := by
  have h := g.sub (constant Q R U k r (Q.mean R f))
  have he : (X - fun _ => v) - (fun _ => Q.mean R f) = X - fun _ => v + Q.mean R f := by
    funext y
    exact sub_sub ..
  rw [he,add_zero] at h
  exact h.mono (Set.Subset.refl _) (by rw [two_mul]; exact add_le_add le_rfl (mean_le Q R g.bound)) le_rfl

def Offset (Q : Model (↥S → A)) (R : Kernel (↥S → A) I)
    (P : Sensor A 0 L) (z : Site) (n k : ℕ) (r θ : ℝ) (U : Set Site)
    (X : (↥S → A) → Direction) (c e a : ℝ) :=
  ∃ v : Direction, ∃ f : I → Direction, Prediction Q k r U R (X - fun _ => v) f c e ∧
    (R.reference P z n n).mass k (θ*r) f ≤ a

theorem Offset.mono (h : Offset Q R P z n k r θ U X c e a)
    (hc : c ≤ c') (he : e ≤ e') (ha : a ≤ a') :
    Offset Q R P z n k r θ U X c' e' a' := by
  obtain ⟨v,f,hf,hp⟩ := h
  exact ⟨v,f,hf.mono (Set.Subset.refl _) hc he,hp.trans ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
