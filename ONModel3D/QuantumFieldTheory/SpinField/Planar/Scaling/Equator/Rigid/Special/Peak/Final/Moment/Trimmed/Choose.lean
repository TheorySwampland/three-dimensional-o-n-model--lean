module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Allocation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two input estimates on physical visits may have different
thresholds. Fix both before seeing the actual sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Trimmed

variable {A B C K M Z W P R T d e η β α V Q : ℝ} {n k m N : ℕ}
    {G : Primitive.Control} {Y : Shell ν B G} {O : Set (FieldLaw 2)}

def Actual (Y : Shell ν B G) (S : LatticeFamily) (p : RealTest) (O : Set (FieldLaw 2))
    (e d C P : ℝ) (m : ℕ) :=
  ∃ K ≥ (1:ℝ), Distance.Each Y e d C (fun F _ w M a _ _ _d =>
    Drift F M a d C → Shelter.Visit ν S p O F w.f → Shrunk F w m a _d P K)

theorem choose (h : UnitPrice.Allocation Y A P α β e d C n)
    (hr : 1 ≤ R) (ht : 1 ≤ T) (hη : 0 < η)
    (hs : Distance.Each Y e d C (fun F _ w _ a _ _ d => TailAt F w a d R T η))
    (hZ : 0 < Z) (he : Shelter.Exterior ν S p O (Chart.floor A) Z W (order k m) N)
    (hk : (2*m:ℕ) ≤ (k:ℝ)*Y.η) (hk' : (2*m:ℕ) ≤ (k:ℝ)*min α η)
    (hd : Travel Y.η α n V) (hV : 1 ≤ V) (hq : Signed Q) :
    Actual Y S p O e d C (scale P T n) m := by
  obtain ⟨E,X,K,hK,N₁,h₁⟩ := h
  obtain ⟨N₂,h₂⟩ := hs
  let F₀ := price Q A V (loss Z W (order k m)) (Inward.amount Y) K R n
  refine ⟨max 1 F₀,le_max_left ..,max (max N₁ N₂) (2*N),?_⟩
  intro F hj w M a q l d' hN hd' hP hw hD hv L c x hu ω g hf hg ℓ hl hh hc hx i
  obtain ⟨hN',hn⟩ := max_le_iff.mp hN
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hN'
  have h₃ := h₁ F hj w M a q l d' hn₁ hd' hP hw hD
  have h₄ := h₂ F hj w M a q l d' hn₂ hd' hP hw
  subst ν
  have h₅ : Basis F Y w M a q d C l d' e A E X K P α β n L ℓ c x ω :=
    ⟨h₃,hu,hf,hl,hh,hc,hx⟩
  have hL := zero_lt_one.trans_le hu.size
  have hℓ := h₅.positive
  refine (h₅.compute hr ht hη h₄ hZ he hn hv hk hk' hd hV hq hg i).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg a)) (by positivity)) (by positivity)

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
