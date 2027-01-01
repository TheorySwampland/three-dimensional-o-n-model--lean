module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Polynomials
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Recursive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Order

/-! At the base point a normalized factor has exactly the next Taylor coefficient of the original tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A]
    {T T' : Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

variable {x : Site} {a : A}

def row (T : Tilt A) (x : Site) (a : A) (z : ℂ) := T.u x a z / z

theorem row_eq (T : Tilt A) (x : Site) (w : Site → A) (z : ℂ) :
    Attach.atom T z x (T.zone.restrict w) = row T x (w x) z := by
  by_cases hx : x ∈ T.zone
  · rw [Attach.atom,Vacuum.initial,dite_eq_left hx]; rfl
  rw [Attach.atom,Vacuum.initial,dite_eq_right hx,row,T.off _ hx]

theorem Smooth.row (h : Smooth T 0) (x : Site) (a : A) :
    AnalyticAt ℂ (Packet.row T x a) 0 := by
  have he : Packet.row T x a = fun z => Attach.atom T z x (T.zone.restrict (fun _ => a)) :=
    funext fun z => (row_eq T x (fun _ => a) z).symm
  rw [he]
  exact h _ _

theorem row_coeff (h : Smooth T 0) (x : Site) (a : A) (i : ℕ) :
    coeff (row T x a) i = ↑(jet (T.u x a) (i+1)) := by
  have hr : coeff (T.u x a) (i+1) = ↑(jet (T.u x a) (i+1)) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]; rfl
    rw [Complex.ofReal_im,(T.real x a).im (T.analytic x a)]
  have he : T.u x a = (fun z : ℂ => z^1) * row T x a := by
    funext z
    rw [Pi.mul_apply,pow_one,row]
    by_cases hz : z = 0
    · rw [hz,T.zero,zero_mul]
    rw [mul_div_cancel₀ _ hz]
  rw [← hr]
  conv_rhs => rw [he]
  have hp : AnalyticAt ℂ (fun z : ℂ => z^1) 0 := analyticAt_id.pow _
  rw [coeff_mul hp (h.row x a)]
  simp only [Attach.power_coeff,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range,Nat.lt_succ_iff]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
