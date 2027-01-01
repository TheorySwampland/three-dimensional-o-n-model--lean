module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Marks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real endpoint charge on the small gate has the full
exchange gain. Its scalar drift costs just one power of the budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)
open Moment.Trial (Envelope Tails schedule)
open Guard (Scope)

variable {F : Frame} {w : Window} {f g ω b : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v B C M q p l H U D E K R η : ℝ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {n : ℕ}

open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (dyadicCost dyadicCost_ge)
open Source.Insertion (cov_comm)

def amount {ν : Construction.Mesh.Grid.Law} (Y : Shell ν B G) :=
  4*Count.volumeCost*Y.D*Y.μ^(-(31/8:ℝ))*dyadicCost Y.η

theorem amount_pos {ν : Construction.Mesh.Grid.Law} (Y : Shell ν B G) :
    0 < amount Y := by
  have hm := Y.fraction.1
  have hd := zero_lt_one.trans_le (dyadicCost_ge Y.small.1)
  have hy := Y.separate.pos
  have hl := Count.volumeCost_pos
  unfold amount
  positivity

theorem marked (h : Scope F Y w M a q p C l H U D E K f g ω)
    (hr : U ≤ R) (hs : Short F J R) (hj : ∀ z, |J z| ≤ U)
    (e : Endpoint.Mode) (he : Endpoint.Active e) (i : Fin 3) :
    |Endpoint.read F w a f ω J i e| ≤ amount Y*U^37*R^(-Y.η) := by
  have hu := h.resources.inner.one
  have hp := zero_lt_one.trans_le hu
  let J' z := J z/U
  have hb : Endpoint.Bound F e J' := by
    intro z
    rw [show J' z = J z/U by rfl,abs_div,abs_of_pos hp,Endpoint.factor]
    refine (div_le_one_of_le₀ (hj _) hp.le).trans ?_
    split
    · exact one_le_rpow (depth_one _) (by norm_num)
    exact le_rfl
  have hn : Short F J' R := fun z hz => hs _ (fun ht => hz (by simp only [J',ht,zero_div]))
  have hB := zero_le_one.trans h.amp
  have ht : 100 ≤ R := by linarith only [h.resources.base,hr]
  have hv := Endpoint.inner h.packet h.pos hB h.data (h.length U le_rfl)
    hu e he hb ht (by norm_num : (0:ℝ) ∈ Icc 0 (1/2)) i
  rw [zero_div,affine,zero_smul,add_zero,hn.early] at hv
  have hJ : Endpoint.read F w a f ω J' i e = Endpoint.read F w a f ω J i e / U := by
    rw [Endpoint.read,Endpoint.read,Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold J'
    ring
  rw [hJ,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hv
  have hc := ((Endpoint.power (h.resources.costs U le_rfl) h.packet.budget hB
    h.pos (F.mass f)).pow 2).bound
  have hm := amount_pos Y
  have hl := zero_lt_one.trans_le (hu.trans hr)
  refine hv.trans ?_
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hm.le)
    (show 0 ≤ R^(-Y.η)*U by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · unfold amount
    ring
  ring

theorem endpoint (h : Scope F Y w M a q p C l H U D E K f g ω)
    (hr : U ≤ R) (hs : Short F J R)
    (hb : ∀ y : Point 2, ‖y‖ ≤ 1 → |b y| ≤ 1)
    (hd : ∀ y : Point 2, ‖y‖ ≤ 1 → |Source.Insertion.drift F.ν (F.t+ω y)/a| ≤ U)
    (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    |Moment.endpoint F w a f ω b J i| ≤ 2*amount Y*U^37*R^(-Y.η) := by
  have hm := mark_bound h.resources.inner.one hr hs hb hd hj
  rw [pair_split]
  exact (abs_add_le ..).trans ((add_le_add
    (marked h hr (hm true).1 (hm true).2 (true,false) (Or.inl rfl) i)
    (marked h hr (hm false).1 (hm false).2 (false,true) (Or.inr rfl) i)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward
end
