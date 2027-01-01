module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Optic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform positive and Hölder costs for the real source plus a unit
perturbation. The constants do not involve the spatial scale. -/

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


def basePrice (K : ℝ) := 100*(K*budget K)
def holderPrice (K : ℝ) := gatePrice K (basePrice K)+1

theorem basePrice_pos (hK : 1 ≤ K) : 0 < basePrice K := by
  have hk := zero_lt_one.trans_le hK
  have hb := zero_lt_one.trans_le (budget_one hK)
  unfold basePrice
  positivity

theorem holderPrice_pos (hK : 1 ≤ K) : 0 < holderPrice K := by
  have hk := zero_lt_one.trans_le hK
  have hb := basePrice_pos hK
  unfold holderPrice gatePrice
  positivity

theorem Height.sources (h : Height w c U Ω) (ho : Optics.Constants F.ν K)
    (hc : Continuous Ω) (hf : 1 ≤ w.f) :
    PositiveSource (F.source (cut w.f) Ω) (basePrice K) ∧ ∀ y z, dist y z ≤ 1 →
    |F.source (cut w.f) Ω y - F.source (cut w.f) Ω z| ≤
      gatePrice K (basePrice K) * dist y z^(1/8:ℝ) := by
  have hk := (h.plain ho).gate ho hf (fun _ => zero_le_one)
    (fun _ _ _ => by norm_num)
  have hp := (cut_smooth w.f).continuous.mul ((flux_smooth ho.free).continuous.comp hc)
  have h₀ : HasCompactSupport (F.source (cut w.f) Ω) :=
    (cut_compact (zero_lt_one.trans_le hf)).mul_right
  refine ⟨⟨⟨hp.integrable_of_hasCompactSupport h₀,h₀⟩,fun y =>
    ⟨mul_nonneg (cut_mem ..).1 (flux_pos F _).le,
      (le_abs_self _).trans ((hk.1 y).trans_eq (mul_one _))⟩⟩,fun y z hz => ?_⟩
  exact (hk.2 z y hz).trans_eq (by rw [mul_one]; rfl)

theorem Accept.source (h : Accept w L c x d) : PositiveSource (input w d) 1 :=
  ⟨⟨((input_family w).spatial d).integrable_of_hasCompactSupport h.wide.compact,
    h.wide.compact⟩,fun y => ⟨h.positive y,(le_abs_self _).trans (h.wide.bounded y)⟩⟩

theorem Height.sourceData (h : Height w c U Ω) (ho : Optics.Constants F.ν K)
    (hc : Continuous Ω) (hf : 1 ≤ w.f) (hB : basePrice K+1 ≤ B) (hd : Accept w L c x d) :
    SourceData (F.source (cut w.f) Ω) (input w d) B (holderPrice K) := by
  obtain ⟨hs,hh⟩ := h.sources ho hc hf
  constructor
  · intro t ht
    refine ⟨compact hs.toCompactSource hd.source.toCompactSource t,fun y => ?_⟩
    exact ⟨add_nonneg (hs.nonneg y) (mul_nonneg ht.1 (hd.positive y)),
      (add_le_add (hs.range y).2 ((mul_le_of_le_one_left (hd.positive y) ht.2).trans
        (hd.source.range y).2)).trans hB⟩
  intro t ht y z hz
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_comm,← mul_sub]
  rw [holderPrice,add_mul,one_mul]
  refine (abs_add_le ..).trans (add_le_add (hh y z hz) ?_)
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hd.wide.smooth y z)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
