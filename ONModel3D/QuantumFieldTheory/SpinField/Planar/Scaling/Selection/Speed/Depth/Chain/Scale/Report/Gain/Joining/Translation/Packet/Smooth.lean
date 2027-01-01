module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Disk

/-! Every physical one-site weight and its signed quadratic divided difference are analytic through the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

variable {N : ℕ} {a : ℝ} {cost : Finset Site → ℝ}

variable {b q : ℂ → Reading} {L : History}

variable {σ η K : ℝ} {ω : ℕ → Finset Site → ℂ}

def Smooth (Z : Tilt A) (t : ℂ) := ∀ i x, AnalyticAt ℂ (fun z => Attach.atom Z z i x) t

omit [Fintype A] [Nonempty A] in
theorem smooth_trial (hd : Z.Disk η K) (hσ : |σ| ≤ 1) (ht : t ∈ ball 0 (min η 1)) :
    Smooth (Quadratic.trial σ Z) t := by
  intro i x
  have ha : AnalyticAt ℂ (fun z => Vacuum.initial Z z i x) (Quadratic.path σ t) := by
    by_cases hi : i ∈ Z.zone
    · simp only [Vacuum.initial,dite_eq_left hi]
      exact (hd.smooth i _).analyticOnNhd isOpen_ball _ (Quadratic.path_mem hσ ht)
    simp only [Vacuum.initial,dite_eq_right hi]
    exact analyticAt_const
  rw [funext (Quadratic.atom_formula Z σ i x)]
  exact (analyticAt_const.fun_mul analyticAt_id).fun_mul
    ((ha.dslope 0).comp (Quadratic.path_analytic σ t))

omit [Fintype A] [Nonempty A] in
theorem Smooth.choice (hz : Smooth Z t) (V : Finset Site) (x : ↥Z.zone → A) :
    AnalyticAt ℂ (fun z => Attach.choice Z z V x) t := by
  simp only [Attach.choice,Finset.prod_apply]
  exact analyticAt_fun_prod _ fun _ _ => hz _ _

theorem Smooth.raw (hz : Smooth Z t) (f : Test A) (W : Finset Site) (T : Finset (Finset Site)) :
    AnalyticAt ℂ (fun z => rawMarked Z f W z T) t := by
  change AnalyticAt ℂ (fun z => ∑ x : ↥Z.zone → A, (entries Z.base Z.zone x:ℂ) *
    (((Attach.marked Z f x) * Attach.choice Z z W x) * Attach.choice Z z (support T) x)) t
  exact analyticAt_fun_sum _ fun x _ => analyticAt_const.mul
    ((analyticAt_const.mul (hz.choice W x)).mul (hz.choice (support T) x))

theorem Smooth.modified (hz : Smooth Z t) (f : Test A) (W : Finset Site) (T : Finset (Finset Site)) :
    AnalyticAt ℂ (fun z => Packet.modified Z z f W T) t := by
  change AnalyticAt ℂ (fun z => ∑ x : ↥Z.zone → A, (entries Z.base Z.zone x:ℂ) *
    (((Attach.marked Z f x) * Attach.choice Z z W x) * (∏ i ∈ support T, Vacuum.initial Z z i) x)) t
  simp only [Finset.prod_apply]
  refine analyticAt_fun_sum _ fun x _ => analyticAt_const.mul
    ((analyticAt_const.mul (hz.choice W x)).mul (analyticAt_fun_prod _ fun i _ => ?_))
  simp only [Attach.times,Pi.smul_apply,smul_eq_mul]
  exact analyticAt_id.mul (hz _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
