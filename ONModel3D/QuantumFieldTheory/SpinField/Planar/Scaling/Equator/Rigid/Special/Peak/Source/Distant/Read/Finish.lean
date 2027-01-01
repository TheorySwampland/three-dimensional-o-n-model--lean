module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Read.Factory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Collapse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two remaining real estimates have common constants whether
the condition is imposed at the last threshold or farther out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

variable {C φ η : ℝ} {mode : Endpoint.Mode}
open Source.Distant (proximity)
open Scale (thin)

open Source.Insertion (coefficient)
open Source.Distant (bulk bulk_pos)
open Equator.Quiet.Profile.Insertion (cut_mem cut_zero)
variable {j : Site → ℝ} {i : Fin 3}

open Source.Distant (capacity capacity_pos center_price proximity_price exterior_sum)
open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
open scoped Classical

theorem charged (hν : IsFreeBoundaryState betaChi ν) (hk : Optics.Constants ν K)
    (hA : Chart.plain K + 1 ≤ A) (S : Shell ν A G) : ChargedTail S := by
  obtain ⟨δ,hδ,e₀,h₀,h⟩ := factory hν hk hA S
  refine ⟨δ,hδ.1,order δ,order_large hδ,e₀,h₀,?_⟩
  intro e he p hp D _
  obtain ⟨E,n,h⟩ := h D
  refine ⟨E,h.positive,n,?_⟩
  intro F hF w M a q l m hn hW hm _ hL hu _ ρ L c x hr ω g hs hg hn' t ht ω' hω R hR mode J hJ hz i
  obtain ⟨b,U,K',φ,N,V,T,Z,C,v,hc,ht',hz',hK,_⟩ :=
    h.make F hF he hp hn hW hm.2 hL hu hr hs hg hn' ht hω
  obtain ⟨ha,hb,hc'⟩ := radius_le (c := c) (x := x) hr.unit hr.size
  have hu := (one_le_inv₀ hr.unit.1).mpr hr.unit.2
  have hP := zero_lt_one.trans_le (hu.trans ha)
  have he' : Z^(δ⁻¹)*(radius ρ L x c)^(order δ) ≤ R :=
    (mul_le_mul_of_nonneg_right hz' (rpow_nonneg hP.le _)).trans hR
  refine (sum_long v hc ht' hc' ha hb he' hJ hz i).trans
    (mul_le_mul_of_nonneg_right hK (rpow_nonneg ?_ _))
  exact (mul_nonneg (zero_le_one.trans h.positive) (rpow_nonneg hP.le _)).trans hR

theorem outer_moment (hν : IsFreeBoundaryState betaChi ν) (hk : Optics.Constants ν K)
    (hA : Chart.plain K + 1 ≤ A) (S : Shell ν A G) : OuterMoment S := by
  obtain ⟨δ,hδ,e₀,h₀,h⟩ := factory hν hk hA S
  refine ⟨order δ,order_large hδ,e₀,h₀,?_⟩
  intro e he p hp D _
  obtain ⟨E,n,h⟩ := h D
  refine ⟨E,h.positive,n,?_⟩
  intro F hF w M a q l m hn hW hm _ hL hu _ ρ L c x hr ω g hs hg hn' t ht J hJ hz i _
  obtain ⟨b,U,K',φ,N,V,T,Z,C,v,hc,ht',hz',_,hK⟩ :=
    h.make F hF he hp hn hW hm.2 hL hu hr hs (hg.wide hr.size c) hn' ht
      (ω' := ω) (fun _ => by simp)
  have hl := one_le_mul_of_one_le_of_one_le hr.size (depth_one c)
  have hv := one_le_rpow hl (zero_le_one.trans (order_large hδ))
  have h₁ := h.positive
  have hh := sum_test v hc ht' hg hJ (fun z hj =>
    (mul_le_mul_of_nonneg_right hz' (zero_le_one.trans hv)).trans (hz z hj)) i
  have h₂ := hK.trans (le_mul_of_one_le_right (zero_le_one.trans h₁) hv)
  have h₃ := hr.unit.1
  have h₄ := depth_pos x
  rw [unscaled hW.slice.size,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity))) (sq_nonneg _)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
