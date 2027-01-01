module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Disk

/-! Read finite experiments from individual coordinates
without altering the analytically selected trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}

variable {M : ℕ} {b D γ L s r : ℝ} {d : Data E F}
    {P : AddSubgroup E} {Q : AddSubgroup F}

variable {seed : ι → ℝ → F → E} {step : ℝ → E → E}


namespace Common

variable (p : Common M C b D γ L s r d seed step)
    {t : ℝ} {m : ℕ → Bool}


open Reference Reflect.Readout Translation
open scoped Classical
variable {A : Type} [MeasurableSpace A] {K : ℝ}

def observe (base : Letters A) (zone : Finset Site) (i : ι)
    (f : Site → A → Test F) (hK : 0 ≤ K) (hf : ∀ x a, ‖f x a‖ ≤ K) :
    Observation p.curve.path A K where
  base := base
  zone := zone
  read x a := if x ∈ zone then test ((f x a).comp (get (fun _ : ι => F) i)) else 0
  off x h _ := ite_eq_right h
  bound x a := by
    split
    · refine (test_norm _).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      exact (mul_le_of_le_one_right (norm_nonneg _) (Bundle.get_norm _)).trans (hf x a)
    rwa [norm_zero]
  P := image ⊤
  Q := image ⊤
  closed := image_closed isClosed_univ
  real := .of_forall p.curve.preserves
  scalar := by
    rintro x a _ ⟨y,_,rfl⟩
    split
    · rw [test_embed,ofReal_im]
    rfl

theorem observe_real [CompleteSpace F] (base : Letters A) {zone : Finset Site} (i : ι)
    (f : Site → A → Test F) (hK : 0 ≤ K) (hf : ∀ x a, ‖f x a‖ ≤ K)
    {x : Site} (hx : x ∈ zone) (a : A) (m : ℕ → Bool) (ht : (t:ℂ) ∈ Metric.ball (0:ℂ) s) :
    ((p.observe base zone i f hK hf).trial m).u x a t = (f x a (p.input m t i):ℂ) := by
  change (if x ∈ zone then test ((f x a).comp (get (fun _ : ι => F) i)) else 0)
    (p.curve.path.v m t) = _
  rw [ite_eq_left hx,← (p.curve.recover ht m).1,test_embed]
  rfl

theorem disks [CompleteSpace F] (hK : 0 ≤ K) :
    ∃ δ R, ∀ (base : Letters A) (zone : Finset Site) (i : ι) (f : Site → A → Test F)
      (hf : ∀ x a, ‖f x a‖ ≤ K) (m : ℕ → Bool), ((p.observe base zone i f hK hf).trial m).Disk δ R := by
  obtain ⟨δ,hδ,hs,hp⟩ := small_disk (K * price C L) p.positive
  exact ⟨δ,_,fun base zone i f hf => (p.observe base zone i f hK hf).disk hK hδ hs hp⟩

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
