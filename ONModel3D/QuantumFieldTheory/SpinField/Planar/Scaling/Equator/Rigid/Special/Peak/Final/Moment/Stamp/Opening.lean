module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the original estimate before changing units. The same
aperture shift applies to every smaller common outer cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

def Sound (F : Frame) (w : Window) (r : Rates) (M a B Λ : ℝ) :=
  ∀ ρ L c x, Range B ρ L c x (margin r M) →
    ∀ ω g, Shape B ρ L c ω → Test B x g →
      ∀ J, (∀ z, |J z| ≤ 1) → ∀ i,
        |readWeighted F (changed w r M B) ω g J i - readWeighted F w ω g J i| ≤
          exp (-(Λ*margin r M))*a^2

structure Opening (F : Frame) (w : Window) {A : ℝ} {G : Primitive.Control} (Y : Shell F.ν A G)
    (r : Rates) (M a q p C K e Λ T : ℝ) : Prop where
  base : Base F Y w (M/2) a q p C w.v K (reach r M)
  measure : Scale F w a p (M/2) C (margin r M) (reach r M)
  fine : Fine r G Y.μ e Y.σ Λ
  lower : 1 ≤ T
  upper : 4*T ≤ reach r M
  delta : Offset.Delta Y T
  first : w.u = (band r M).u
  second : w.v = (band r M).v

namespace Opening

variable (h : Opening F w Y r M a q p C K e Λ T)
include h

theorem smaller {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hl : ℓ ≤ w.L) :
    Opening F (shrink w ℓ) Y r M a q p C K e Λ T := by
  obtain ⟨d,f,b,k,hc,hp,hd⟩ := h.measure
  exact ⟨h.base.small_window hℓ hl,⟨d,f,b,k,hc,hp,hd⟩,h.fine,h.lower,h.upper,h.delta,
    h.first,h.second⟩

theorem sound (B : ℝ) : Sound F w r M a B Λ := by
  intro ρ L c x d ω g hs hg J hj i
  rcases le_total B 1 with hb|hb
  · have hv : middle r M B ≤ w.v := by
      rw [h.second]
      exact exp_le_exp.mpr (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (log_nonpos d.positive.le hb) zero_le_two))
    rw [changed,max_eq_left hv,show widen w w.v = w from rfl,sub_self,abs_zero]
    positivity
  have hm := h.fine.sufficient h.measure.domain
  obtain ⟨hv,h₂,ht⟩ := h.fine.aperture_size hm hb d.small
  rw [← h.first,← h.second] at hv
  rw [← h.second] at h₂
  rw [changed,max_eq_right hv.1]
  exact (h.measure.compare h.base h.delta h.lower hv h₂ hb hs d hg hj i).trans
    (mul_le_mul_of_nonneg_right (h.fine.cost_le hm h.upper (exp_pos _).le ht) (sq_nonneg _))

end Opening

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
