module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slit.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inner and outer ends of a slit use opposite cuts. The
closed lower graph at the inner circle retains the boundary
convention of the open annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot (charge)

def room (t d : ℝ) := Shoulder.box ⟨0,t⟩ (d*t/128) (2*(d*t/2))

variable {S : Finset Sweep.Site → ℝ} {d t v p p₀ C α : ℝ} {X H Y : Set ℂ}

private theorem test (ht : 0 < t) (hd : d ∈ Ioc (0:ℝ) (1/8))
    (hv : 1024*v ≤ d*t) (hp : 128*v ≤ p*(d*t))
    (hx : Sweep.Window X) (hu : X ⊆ tip t v) :
    Shoulder.Test (1/2048) p ⟨0,t⟩ (d*t/128) (d*t/2) (Contact.Graph.arc t) X := by
  refine ⟨hx,fun z hz => ?_⟩
  have hh := hu hz
  change |z.re-0| < 3*v ∧ |z.im-t| < 5*v at hh
  rw [sub_zero] at hh
  have hb := mul_le_mul_of_nonneg_right hd.2 ht.le
  have hi := Contact.Graph.arc_lip ht (x := z.re) (y := 0)
    (by linarith only [hh.1,hv,hb,ht]) (by rw [abs_zero]; positivity)
  have he : Contact.Graph.arc t 0 = t := by
    simp [Contact.Graph.arc,Real.sqrt_sq ht.le]
  rw [he,sub_zero,abs_sub_comm] at hi
  constructor
  · change |z.re-0| ≤ _
    rw [sub_zero]
    linarith only [hh.1,hv,mul_pos hd.1 ht]
  exact (abs_sub_le z.im t _).trans (by linarith only [hi,hh.1,hh.2,hp,abs_nonneg z.re])

private theorem closed_disk (ht : 0 < t) (hd : d ∈ Ioc (0:ℝ) (1/8))
    {z : ℂ} (hz : z ∈ room t d) :
    ‖z‖ ≤ t ↔ z.im ≤ Contact.Graph.arc t z.re := by
  have hy := (Contact.Slit.inside ht hd.1 (by linarith only [hd.2]) hz).1
  have hx : |z.re| ≤ 99*t/100 := by
    have h : |z.re-0| < d*t/128 := hz.1
    rw [sub_zero] at h
    linarith only [h,mul_le_mul_of_nonneg_right hd.2 ht.le,ht]
  have h₀ := (by positivity : 0 ≤ t/10).trans (Contact.Graph.arc_lower ht hx)
  rw [← sq_le_sq₀ (norm_nonneg _) ht.le,Complex.sq_norm,Complex.normSq_apply,
    ← sq_le_sq₀ hy.le h₀,Contact.Graph.arc_sq ht hx]
  constructor <;> intro h <;> linarith only [h]

theorem arc_price (hs : Submodular S) (he : ExteriorMonotone S)
    (hl : Contact.Local S α p₀ C) (hp : p ∈ Ioc (0:ℝ) p₀)
    (ht : 0 < t) (hd : d ∈ Ioc (0:ℝ) (1/8))
    (hv : 1024*v ≤ d*t) (hvp : 128*v ≤ p*(d*t))
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hy : Sweep.Window Y)
    (hu : X ⊆ tip t v) (hb : Disjoint H X) (ha : Disjoint X Y)
    (hfar : Disjoint (room t d) Y)
    (h : (∀ z ∈ room t d, z ∉ X → (z ∈ H ↔ ‖z‖ < t)) ∨
      (∀ z ∈ room t d, z ∉ X → (z ∈ H ↔ t < ‖z‖))) :
    charge S X H Y ≤ C*p^α := by
  have hw : Sweep.Window (room t d) := Shoulder.window_box ..
  have h₀ : d ≤ 1/2 := by linarith only [hd.2]
  have hf := Contact.Slit.frame ht hd.1 h₀
  have hq := test ht hd hv hvp hx hu
  rcases h with h|h
  · let A := {z : ℂ | z.im < Contact.Graph.arc t z.re}
    have hA : Shoulder.Cut (Contact.Graph.arc t) A :=
      ⟨measurableSet_lt Complex.measurable_im
        ((Contact.Graph.measurable_arc t).comp Complex.measurable_re),
        fun _ hz => hz,fun _ hz => le_of_lt hz⟩
    refine le_trans (Shoulder.local_charge hs he hw hx hA.measurable hh hy hb ha hfar ?_)
      (hl hp hf hA hq)
    intro z hz hn
    rw [h z hz hn,← Arm.Opening.disk,Contact.Slit.lower ht
      (Contact.Slit.inside ht hd.1 h₀ hz).1]
    rfl
  let A := {z : ℂ | z.im ≤ Contact.Graph.arc t z.re}
  have hA : Shoulder.Cut (Contact.Graph.arc t) A :=
    ⟨measurableSet_le Complex.measurable_im
      ((Contact.Graph.measurable_arc t).comp Complex.measurable_re),
      fun _ hz => hz.le,fun _ hz => hz⟩
  refine le_trans (Shoulder.local_charge hs he hw hx hA.measurable.compl hh hy hb ha hfar ?_)
    ((Shoulder.fee_flip S (room t d) X A).symm.trans_le (hl hp hf hA hq))
  intro z hz hn
  rw [h z hz hn,← not_le,closed_disk ht hd hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price
end
