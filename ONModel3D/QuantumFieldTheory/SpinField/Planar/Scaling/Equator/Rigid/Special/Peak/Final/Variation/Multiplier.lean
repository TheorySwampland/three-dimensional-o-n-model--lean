module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Reader
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform approximation inside a field reading with a varying optical multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

def lamp (ν : ProbabilityMeasure (SpinConfiguration 2)) (ω b : Point 2 → ℝ) (t : ℝ) :=
  fun x => codim ν (ω x + t*b x)

def fee (A : ℝ) (n : ℕ) (K H : ℝ) := (((n+1:ℕ):ℝ)+2) * (K*(A*H))

theorem lamp_continuous (hν : IsFreeBoundaryState betaChi ν) (ho : Continuous ω)
    (hb : Continuous b) (t : ℝ) : Continuous (lamp ν ω b t) :=
  (optical_smooth hν).continuous.comp (ho.add (continuous_const.mul hb))

theorem Reader.optical (h : Reader R K J) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Uniform ν (n+1) A) (ho : Continuous ω) (hb : Continuous b)
    (hb' : ∀ x, |b x| ≤ 1) (hu : Signal R H u) :
    Jet (n+1) (fee A n K H) (fun t => J (lamp ν ω b t * u) t) := by
  let c := fun k x => term ν k (ω x) (b x)
  have hc (k : ℕ) : Continuous (c k) :=
    (term_continuous hν k).comp (ho.prodMk hb)
  have hA := zero_le_one.trans ha.1
  refine h.expand (c := fun k => c k * u) (mul_nonneg hA hu.nonneg)
    (fun k => compact_mul hu.compact (hc k)) (fun k hk => ?_)
    (fun t => compact_mul hu.compact (lamp_continuous hν ho hb t))
    (fun t x hx => by simp [hu.support x hx]) (fun t x => ?_)
  · refine ⟨compact_mul hu.compact (hc k),fun x hx => by simp [hu.support x hx],
      fun x => ?_⟩
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (term_bound ha hk.le _ (hb' x)) (hu.bound x) (abs_nonneg _) hA
  simp only [Pi.mul_apply,c,← mul_assoc,← Finset.sum_mul,← sub_mul,abs_mul]
  exact (mul_le_mul (Variation.optical hν ha (ω x) (hb' x) t) (hu.bound x)
    (abs_nonneg _) (by positivity)).trans_eq (mul_right_comm ..)

def load (ν : ProbabilityMeasure (SpinConfiguration 2)) (ω b u f : Point 2 → ℝ) (t : ℝ) :=
  lamp ν ω b t * affine u f t

theorem Reader.load (h : Reader R K J) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Uniform ν (n+1) A) (ho : Continuous ω) (hb : Continuous b)
    (hb' : ∀ x, |b x| ≤ 1) (hu : Signal R H u) (hf : Signal R H f) :
    Jet (n+1) (fee A n K H + fee A n K H) (fun t => J (Variation.load ν ω b u f t) t) := by
  refine ((h.optical hν ha ho hb hb' hu).add
    (h.optical hν ha ho hb hb' hf).times).congr fun t _ => ?_
  have hl := lamp_continuous hν ho hb t
  rw [Variation.load,affine,mul_add,mul_smul_comm,
    h.add (compact_mul hu.compact hl) (compact_scale (compact_mul hf.compact hl) _),h.scale]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
