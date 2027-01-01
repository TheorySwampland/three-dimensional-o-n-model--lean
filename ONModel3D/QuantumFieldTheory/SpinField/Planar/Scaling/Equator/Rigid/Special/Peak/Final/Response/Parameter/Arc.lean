module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Interpolate.Ratio
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The partition-weighted increment is a polynomial combination of four
arcs with the same denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}


open Interpolate (Controlled)

def roll (F : Frame) (w : Window) (a : ℝ) (Ω : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3)
    (b d : State w) (e : Mode) (t : ℝ) :=
  term F w a Ω J i b d e (t/2) * partition F (input w b) (input w d) t

def inc (R : State w → ℝ) (b d : State w) (t : ℝ) :=
  R (b + (t/2) • d) - R b

def half (f : ℝ → ℝ) (t : ℝ) := (t/2)*f t

theorem formula (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hb : b.2 = 0) (a : ℝ) (Ω : Point 2 → ℝ) (d : State w) (J : Site → ℝ)
    (i : Fin 3) (t : ℝ) :
    let Q := roll F w a Ω J i b d
    inc (reader F w a Ω J i) b d t * partition F (input w b) (input w d) t =
      (weighted F w a (input w b) Ω J i (input w d) t - half (Q (false,true)) t) -
        half (fun x => Q (true,false) x - half (Q (true,true)) x) t := by
  intro Q
  rw [inc,along hρ hA hf hb,start_read hb,weighted,change]
  simp only [half,Q,roll]
  ring

theorem control_sub {f g : ℝ → ℝ} (h : Controlled C p f) (k : Controlled K p g) :
    Controlled (C+K) p (fun t => f t-g t) := by
  intro r hr
  obtain ⟨u,hu,he⟩ := h r hr
  obtain ⟨v,hv,hd⟩ := k r hr
  rw [add_mul]
  refine ⟨_,hu.sub hv,fun t ht => ?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub ..).trans (add_le_add (he t ht) (hd t ht))

theorem control_half {f : ℝ → ℝ} (h : Controlled C p f) :
    Controlled C p (half f) := by
  intro r hr
  obtain ⟨u,hu,he⟩ := h r hr
  refine ⟨half u,((hu.times.scale (1/2)).mono ?_).congr (fun t _ => ?_),fun t ht => ?_⟩
  · exact mul_le_of_le_one_left hu.nonneg (by norm_num)
  · unfold half; ring
  rw [half,half,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2]))).trans (he t ht)

theorem control (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hf : 0 < w.f)
    (hb : b.2 = 0)
    (hy : Controlled C p (weighted F w a (input w b) Ω J i (input w d)))
    (hx : ∀ e, Active e → Controlled K p (roll F w a Ω J i b d e)) :
    Controlled (C+K+(K+K)) p (fun t =>
      inc (reader F w a Ω J i) b d t * partition F (input w b) (input w d) t) := by
  simp_rw [formula hρ hA hf hb]
  exact control_sub (control_sub hy (control_half (hx _ (Or.inr rfl))))
    (control_half (control_sub (hx _ (Or.inl rfl)) (control_half (hx _ (Or.inl rfl)))))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
