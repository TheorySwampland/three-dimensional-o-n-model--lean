module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Assemble

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near

open Finset Network Network.Flow Filter
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid chargeSet)
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size)
open scoped Classical Topology
variable {A Θ κ : Type} [Fintype A] [Fintype Θ] {m r : ℕ} {Ω : Type*}
    {Δ D M u σ α L d J : ℝ} {F : Frame κ}
    (S : Step F u Δ σ m A Θ) (X : Exterior Ω A (Mass F u) m)

local notation "E" => Mass F u
local notation "Z" => Table.Map F.Tone × (A → E)
local notation "Sites" => Active m S.r

structure Result (r : ℕ) (C α d J : ℝ)
    (s : Sites) (j : Fin s.val.card → Mode A) (k : Fin s.val.card) where
  pass : Pass A E m r
  limit : ∀ w x, ‖pass.edit w x‖ ≤ J * ‖x‖
  price : ∀ θ (v : A → E),
    weight S θ s j * ‖pass.advance (input S.mark (j k) v)‖ ≤
      (2*(width m:ℝ)^(Δ-d)*size v) * chargeSet C α s.val
  observe : ∀ ω, let x := input S.mark (j k) (X.source ω (site s.val k))
    (∑ w, X.variation ω (site s.val k) w * symbol S.mark s.val j w) +
      ∑ w, X.base ω w * pass.edit w x = X.test ω (pass.advance x)

def Passage (z : Z) (r : ℕ) (L d J : ℝ) (s : Sites) (j : Fin s.val.card → Mode A)
    (k : Fin s.val.card) :=
  ∃ (N M : ℕ) (f : Fin s.val.card → ℕ) (T : Tests Ω A E m) (ρ B : ℝ),
    B^N ≤ J ∧ ρ^N = (width m:ℝ)^d ∧
    Budget.Ledger T r ρ B L (univ.erase k) f (leg S z s j) M N ∧
    (∀ ω, T.row ω = X.base ω) ∧ (∀ ω, T.read ω N = X.test ω) ∧
    ∀ ω, T.read ω 0 (input S.mark (j k) (X.source ω (site s.val k))) =
      ∑ w, X.variation ω (site s.val k) w * symbol S.mark s.val j w

variable {U : A → Mass F u}

theorem finish (h : S.Estimate D α) (hM : 0 < M) (hΔ : Δ ≤ 3)
    (hu : ‖(S.scalar S.op.base U,U)‖ ≤ M) :
    ∀ᶠ z in 𝓝 (S.op.base,U), ∀ X : Exterior Ω A E m, ∀ s j k,
      Passage S X z r L d J s j k →
      Nonempty (Result S X r (L^3 * price S D M α) α d J s j k) := by
  filter_upwards [product S h hM hΔ hu] with z hz X s j k hr
  obtain ⟨N,M₀,f,T,ρ,B,hw,ht,hc,he,hl,hi⟩ := hr
  obtain ⟨P,hp,hb,hy⟩ := hc.total
  refine ⟨⟨P,fun w x => ?_,fun θ v => ?_,fun ω => ?_⟩⟩
  · have hh := hy w x
    rw [Nat.sub_zero] at hh
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (hh.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))
  · have hL := zero_le_one.trans hc.unit
    have hx := hb (input S.mark (j k) v)
    rw [pow_zero,one_mul,ht,card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin] at hx
    have hd := Real.rpow_pos_of_pos (mesh_pos m) d
    have ha := mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hd).mpr hx)
      (show 0 ≤ weight S θ s j from prod_nonneg fun _ _ => norm_nonneg _)
    have he := mul_le_mul_of_nonneg_left (hz θ s j k v)
      (mul_nonneg (inv_pos.mpr hd).le (pow_nonneg (pow_nonneg hL 3) s.val.card))
    refine ha.trans (le_trans (le_of_eq ?_) (he.trans_eq ?_))
    · ring
    rw [charge_mul,Real.rpow_sub (mesh_pos m)]
    ring
  · dsimp only
    rw [← hi,← he,← hl]
    exact hp ω _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near
end
