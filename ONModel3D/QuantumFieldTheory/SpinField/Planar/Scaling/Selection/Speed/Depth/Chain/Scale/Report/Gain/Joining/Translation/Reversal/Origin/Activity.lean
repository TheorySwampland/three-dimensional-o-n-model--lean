module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Activity

/-! Compute a labelled seed before summing over the alphabet. The passive letters are retained in the measure and the support records only active visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

def labelledSource (l : ℕ) : N (Mark F u r X) :=
  Seed.polynomial (Seed.augment S) (Seed.augmented J U W t) W c l (fun _ => (1,t⁻¹ • v))

omit [Fintype A] in
theorem labelled_degree (ht : t ≠ 0) (n : ℕ) :
    Seed.coeff (D.recipe (Seed.augment S))
      (Seed.initial (Seed.augment S) (Seed.augmented J U W t) W c) (t,t,v) n =
    t^n • Seed.project F u r X ((marked D).reverse (labelledSource S v J U W t c) n) := by
  let Q := Seed.initial (Seed.augment S) (Seed.augmented J U W t) W c
  have hQ (l j : ℕ) (hj : j ≠ 0) : Q l j = 0 := ite_eq_right hj
  have hs : t • ((1,t⁻¹ • v) : ℝ × V) = (t,v) :=
    Prod.ext (mul_one _) (smul_inv_smul₀ ht v)
  have h := marked_scaled D (Seed.augment S) Q ((1,t⁻¹ • v) : ℝ × V) hQ t n
  rw [hs] at h
  exact h

omit [Fintype A] in
theorem labelled_activity (ht : t ≠ 0) :
    Seed.activity D S J U W t v c =
      ∑' n, t^n • Seed.project F u r X ((marked D).reverse (labelledSource S v J U W t c) n) :=
  tsum_congr fun n => labelled_degree D S v J U W t c ht n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
