module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Bound

/-! Uniform high-band decay after summing all corrections. The only
extra power is the scaling dimension of the distinguished letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Network Network.Flow
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid chargeSet)
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size residue size_residue)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A Θ κ : Type} [Fintype A] [Fintype Θ] {m r : ℕ}
    {Δ D M u σ α L d z : ℝ} {F : Frame κ} {S : Step F u Δ σ m A Θ}

local notation "G" => Mass F u

def Decay (S : Step F u Δ σ m A Θ) (b : Bundle A (Mass F u) m r S.r)
    (U : A → G) (L d : ℝ) : Prop :=
  ∀ s j k (v : A → G),
    ‖(b.sweep s j (site s.val k)).output v‖ ≤ L^s.val.card * (width m:ℝ)^(-d) *
      (‖input S.mark (j k) v‖ * ∏ l ∈ univ.erase k, leg S s j l U)

variable {b : Bundle A (Mass F u) m r S.r} {U : A → Mass F u}
    (h : S.Estimate D α) (hM : 0 < M) (hΔ : Δ ≤ 3) (hu : ‖(S.scalar S.op.base U,U)‖ ≤ M)
    (hL : 0 < L) (hd : Decay S b U L d)

include h hM hΔ hu hL hd

theorem priced (v : Children A G m) (hv : ∀ i, size (v i) ≤ z) :
    b.Priced S.weights v (L * price S D M α) α ((width m:ℝ)^(Δ-d) * z) := by
  intro θ s j i hi
  let k := s.val.equivFin ⟨i,hi⟩
  have he : site s.val k = i := congrArg Subtype.val (s.val.equivFin.symm_apply_apply ⟨i,hi⟩)
  have hh := hd s j k (v i)
  rw [he] at hh
  have hp := product_price h hM hΔ θ s j k U (v i) hu
  have hb := mesh_pos m
  have hz := chargeSet_pos (α := α) (price_pos S D M α) s.val
  have ht := hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hv i) (Real.rpow_pos_of_pos hb _).le) hz.le)
  refine (mul_le_mul_of_nonneg_left hh (prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  rw [charge_mul,sub_eq_add_neg,Real.rpow_add hb]
  ring

theorem residual (p : Law A) (v : Children A G m) (hz : 0 ≤ z)
    (hv : ∀ i, size (v i) ≤ z) :
    size (b.output S.weights (fun i => residue p (v i))) ≤
      (2*Bundle.cost A S.C (L * price S D M α) α) * (width m:ℝ)^(Δ-d) * z := by
  have hh := priced h hM hΔ hu hL hd (fun i => residue p (v i))
    (fun i => (size_residue p _).trans (mul_le_mul_of_nonneg_left (hv i) zero_le_two))
  have := mesh_pos m
  exact (Bundle.bound_size hh S.positive (mul_pos hL (price_pos S D M α))
    (by positivity) h.nonneg h.summable).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
