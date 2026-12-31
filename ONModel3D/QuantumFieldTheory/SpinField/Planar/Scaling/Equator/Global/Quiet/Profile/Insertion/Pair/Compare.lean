module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Join
import Mathlib.Tactic.Linarith

/-! A pair of independently chosen holes is replaced by a common
ball. The comparison error is local except for the two means,
which may be estimated separately at a fixed radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Price (Paid)
open Rigid.Special.Source.Insertion (mean_sub mean_smul mass_pos)

variable {F : Frame} {T : Rate F.ν} {B C a r x l b d σ K H u v D w M N : ℝ}
    {P : Pricing F.ν B} {z : Site} {f : Point 2 → ℝ}

def interaction (F : Frame) (z : Site) := shift z F.A * F.A

def joinCost (D E G A J M N : ℝ) :=
  ((D+1)*E*(G+A) + (D+1)*A*G) + A*A*J + M*N

theorem Pairing.compare (p : F.Pairing f z d d D) (h : F.Chain T C a r x l b)
    (hl : F.Ready P l) (hd : T.margin*b = d) (hs : 8*d ≤ 1)
    (hσ : σ ∈ Ioc 0 T.E.α) (hr : r ≤ σ/2) (hx : 0 ≤ x) (he : exp (-(x/8)) ≤ l)
    (hρ : F.ρ ≤ l^2) (hk : Edge K) (hK : 0 < K)
    (hf : PositiveSource f B) (hH : 0 ≤ H)
    (hh : ∀ j ∈ ({0,z} : Finset Site), ∀ y, dist y (F.position j) ≤ 34*b →
      |f y - f (F.position j)| ≤ H * dist y (F.position j)^σ)
    (ω : Point 2 → ℝ) (hu : u ∈ Icc l b) (hv : v ∈ Icc l b)
    (hw : 8*w ≤ 1) (ha : 8*b ≤ ‖F.position z‖) (hc : ‖F.position z‖ + 4*b ≤ w)
    (hm : |F.mean f (F.insert u 0 f ω)| ≤ M)
    (hn : |F.mean f (F.insert v z f ω)| ≤ N) :
    let E := fun j => F.changeCost P T C K H σ a r x d b +
      B * P.magnetic * |F.correction b j ω| * d^(-(3/4:ℝ))
    let A := P.A * prediction F.A (Count.inner (exp F.t) b)
    |F.pair u v z f ω - F.mean f (F.mask w 0 f (F.interaction z))| ≤
      joinCost D (E 0) (E z) A (expense (8*w)*P.C) M N := by
  have hb := hu.1.trans hu.2
  have hb' := hl.positive.trans_le hb
  have hbd := (le_mul_of_one_le_left hb'.le
    (by linarith only [T.margin_ge] : 1 ≤ T.margin)).trans_eq hd
  have hb₀ := hl.extend hb (by linarith only [hs,hbd])
  have ht := (h b ⟨hb,le_rfl⟩ b ⟨le_rfl,by linarith only [hb']⟩).prepared
  have h₁ := h.restore hl hd hs hσ hr hx he hρ hk hK hf hH (hh 0 (by simp)) ω hu
  have h₂ := h.restore hl hd hs hσ hr hx he hρ hk hK hf hH (hh z (by simp)) ω hv
  have h₃ (j : Site) := (hb₀.paid_terminal le_rfl hb₀.small hf ht.scalar.bounded
    ht.inner_scalar j).extend (F.region_mono j hbd)
  have hj := hb₀.paid_join hw hf ht.scalar.bounded ht.scalar.bounded ht.inner_scalar
    ht.inner_scalar z ha hc
  have heq : shift 0 F.A * shift z F.A = F.interaction z := by
    rw [shift_zero,mul_comm,interaction]
  rw [heq] at hj
  exact p.separate h₁ h₂ (h₃ 0) (h₃ z) hj hm hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
