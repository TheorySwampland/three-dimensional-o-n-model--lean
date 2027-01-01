module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For the unmodified pair the two magnetic normalization factors
are constant across the sum. Recover the ordinary spatial moment
from the endpoint estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

theorem unscaled {J : Site → ℝ} (ha : 0 < a) (i : Fin 3) :
    (∑ z ∈ box (F.extent w.L), J z * Source.Insertion.coefficient F w.a w.L i z *
      F.pair w.u w.v z f ω) = a^2 * Endpoint.read F w a f ω J i (false,false) := by
  rw [Endpoint.read,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change _ = a^2 * (_ * Source.Insertion.cov F f (Source.Cloud.leg F a w.u 0 f ω)
      (Source.Cloud.leg F a w.v z f ω))
  rw [← Source.Cloud.pair_leg]
  field_simp

theorem ChargedTail.tail {S : Shell ν A G} (h : ChargedTail S) : TailMoment S := by
  obtain ⟨α,hα,C,hC,e₀,h₀,h⟩ := h
  refine ⟨α,hα,C,hC,e₀,h₀,?_⟩
  intro e he p hp D hD
  obtain ⟨K,hK,N,h⟩ := h e he p hp D hD
  refine ⟨K,hK,N,?_⟩
  intro F hF w M a q l d hM hW hd hf hL hu hA ρ L c x hr ω g hs hg hn η hη ω' he' R hR J hJ hz i
  have hh := h F hF w M a q l d hM hW hd hf hL hu hA ρ L c x hr ω g hs
    (hg.wide hr.size c) hn η hη ω' he' R hR (false,false) J (by
      simpa only [Endpoint.Bound,Endpoint.factor,Bool.false_eq_true,ite_false] using hJ) hz i
  rw [unscaled hW.slice.size,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
