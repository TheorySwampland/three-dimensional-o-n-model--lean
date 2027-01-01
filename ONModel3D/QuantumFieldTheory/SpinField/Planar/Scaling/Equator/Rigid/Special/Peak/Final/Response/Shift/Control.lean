module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Shift.Plain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All positive source arcs for a change of the second aperture carry
a positive power of that aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}


open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource Pricing)
open Source.Tail (Mixture Patch)
open Moment.Trial (SourceData)
open Source.Expansion (compact affine)

variable {d : State w} {H : ℝ}

open Moment.Trial (Length Resources)
open Moment.Endpoint (Mode Active Bound)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Interpolate (Controlled)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {J : Site → ℝ}
  {p l R Z V q₀ M₀ E₀ : ℝ} {i : Fin 3} {e : Mode}

open Moment.Offset (widen)
namespace Shift

variable {J₁ : Site → ℝ} {b : State w} {σ : ℝ}


theorem transfer {f : ℝ → ℝ} (h : Controlled C p f) (hd : C ≤ D) : Controlled D p f := by
  intro r hr
  obtain ⟨u,hu,he⟩ := h r hr
  exact ⟨u,hu.mono (mul_le_mul_of_nonneg_right hd (rpow_nonneg hr.1.le _)),
    fun t ht => (he t ht).trans (mul_le_mul_of_nonneg_right hd hr.1.le)⟩

theorem charge (h : Offset.Setup F Y w M a q₀ p C l H R (input w b) Ω (input w d))
    (hσ : Y.σ ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc w.v w.u) (hv' : v ∈ Ioc (0:ℝ) 1)
    (hl : v^3 ≤ l) (hd : Accept w L c x d) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3)
    (hb : b.2 = 0) :
    Controlled (11*R^101*v^(Y.σ/4)) (exponent Y.σ) (fun t =>
      inc (difference F w a Ω J i v) b d t * partition F (input w b) (input w d) t) := by
  have hp := h.packet
  have hρ := h.patch.smooth
  have hf := zero_lt_one.trans_le hp.test
  have hA := (frame_bound hp)
  simp_rw [expand hρ hA hf hb]
  have hm := shifted h hσ hv hv' hl hd hj
  refine transfer (control_sub
    (control_sub (plain_bound h hσ hv hv' hl hj i) (control_half (hm (false,true) i)))
    (control_half (control_sub (hm (true,false) i) (control_half (hm (true,true) i))))) ?_
  have hu := hv'.1
  have ht : 0 ≤ cost R v Y.σ := by unfold cost; positivity
  have he := le_mul_of_one_le_left ht h.threshold_one
  unfold cost at *
  linarith only [he]

theorem arcs (hp : Packet F Y w M a q₀ p C l)
    (ho : Optics.Constants F.ν K) (hr : Ready F Y.P K)
    (hh : Height w c Z Ω) (hc : Continuous Ω)
    (hs : Length F w Ω M p R) (hu : Trial.Budget Y C (holderPrice K) R)
    (hm : Y.P.C^2 ≤ R) (hw : R⁻¹ ≤ w.a) (hf : 4*w.L ≤ R)
    (hv : v ∈ Icc w.v w.u) (hv' : v ∈ Ioc (0:ℝ) 1)
    (hl : v^3 ≤ l) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) (x : Point 2) :
    Arcs w L c x (start F w Ω hc ho.free) (difference F w a Ω J i v) F
      (4*Y.P.C^2) (exponent Y.σ) (11*R^101*v^(Y.σ/4)) := by
  have hB : 0 ≤ B := by linarith only [hr.1]
  have hσ : Y.σ ∈ Ioc (0:ℝ) 1 :=
    ⟨Y.holder.1,by linarith only [Y.reserve,Y.small.2]⟩
  have hz := hσ.1
  have hR : 0 < R := by linarith only [hu.base]
  have h₀ := hv'.1
  have ht := zero_lt_one.trans_le hp.test
  have hρ := hr.2.2.1
  have hA := (frame_bound hp)
  have hb := input_start F w Ω hc ho.free ht hp.edge
  refine ⟨(smooth (w := widen w v) hρ hA ht a Ω J i).sub (smooth hρ hA ht a Ω J i),
    by positivity,by unfold exponent; positivity,?_,?_,?_⟩
  · intro d hd
    rw [hb]
    exact (hh.patch ho hc hp.test hr hd).square_normalized rfl
  · rw [hb]
    have ht' := (hh.sources ho hc hp.test).1
    exact zero_lt_one.trans_le (Frame.mass_one ho.free hρ ht'.toCompactSource ht'.nonneg)
  intro d hd
  apply charge (Y := Y) (M := M) (q₀ := q₀) (p := p) (C := C) (l := l) (H := holderPrice K)
    _ hσ hv hv' hl hd hj i rfl
  rw [hb]
  exact ⟨hp,hh.sourceData ho hc hp.test hr.2.1 hd,hB,(holderPrice_pos ho.price.1).le,
    hs,hu,hm,hw,hf,hh.patch ho hc hp.test hr hd⟩

end Shift
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
