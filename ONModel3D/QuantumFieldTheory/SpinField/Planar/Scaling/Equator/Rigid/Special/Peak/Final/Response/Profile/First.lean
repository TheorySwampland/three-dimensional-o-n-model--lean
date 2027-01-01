module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Trimmed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The gain coordinate of every positive derivative of the lifted
profile retains the full spatial decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Response (Family)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}



theorem Jet.restrict (h : Jet (shrink w w.L) q r m D) (he : w.f ≤ w.L) : Jet w q r m D := by
  intro i hi hm v hv
  have hb := h i hi hm v hv
  have he' : 4*w.f ≤ 4*(shrink w w.L).f := mul_le_mul_of_nonneg_left he (by norm_num)
  exact ⟨hb.positive,fun y hy => hb.value y (hy.trans he'),
    fun y z hy hz hd => hb.change y z (hy.trans he') (hz.trans he') hd⟩

theorem Jet.product (h : Jet w q r m D) (hD : 1 ≤ D)
    (hj : j ≤ m) (v : Fin j → E) (hv : ∀ i, ‖v i‖ ≤ 1) (s : OrderedFinpartition j) :
    Local w (fun _ => 1) ((2*D)^m)
      (fun y => ∏ i, iteratedFDeriv ℝ (s.partSize i) (fun t => q t y) r (v ∘ s.emb i)) := by
  have hh := Local.finite_product (Finset.univ : Finset (Fin s.length))
    (fun i y => iteratedFDeriv ℝ (s.partSize i) (fun t => q t y) r (v ∘ s.emb i))
    (fun i => h _ (s.partSize_pos i) ((s.partSize_le i).trans hj) _ (fun _ => hv _))
  exact hh.mono (fun _ => zero_le_one) (pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le one_le_two hD)
    (by rw [Finset.card_univ,Fintype.card_fin]; exact s.length_le.trans hj))

def charge (m j : ℕ) (D A K U : ℝ) :=
  orderPrice j * (2*(2*D)^m * (100*(A*(budget K * U^3))))

theorem primary (h : Height w c U (q r)) (ho : Optics.Constants F.ν K)
    (ha : Rated F (m+1) A) (hq : Family q) (hd : Jet w q r m D)
    (hD : 1 ≤ D) (hj : j ≤ m) (v : Fin j → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    Local w (fun y => decay (y-c)) (charge m j D A K U)
      (fun y => iteratedFDeriv ℝ j (flux F ∘ fun t => q t y) r v) := by
  have hu := zero_lt_one.trans_le h.size
  have hh := zero_lt_one.trans_le hD
  have hh' := zero_lt_one.trans_le ha.1
  have hk := zero_lt_one.trans_le (budget_one ho.price.1)
  simp_rw [scalar_chain (hq.single _) (flux_smooth ho.free)]
  refine Local.finite_sum _ (by positivity) ?_
  intro s
  have he : 0 ≤ budget K * U^3 := by positivity
  exact (hd.product hD hj v hv s).product
    (optic h ho.free ha (s.length_le.trans hj) he (fun y => (decay_pos (y-c)).le)
      (fun y z hy hz ht u hu => (h.segment ho hy hz ht hu).2))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
