module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near.Collect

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
open UniqueCFT.Report (Law)
open Precision.Activity (residue size_residue)

variable {A Θ κ : Type} [Fintype A] [Fintype Θ] [Nonempty A]
    {m r : ℕ} {Ω : Type*} {Δ D M u σ α L d J : ℝ} {F : Frame κ}
    (S : Step F u Δ σ m A Θ) {U : A → Mass F u}
local notation "E" => Mass F u

theorem corrected (h : S.Estimate D α) (hM : 0 < M) (hΔ : Δ ≤ 3)
    (hu : ‖(S.scalar S.op.base U,U)‖ ≤ M) (hL : 0 < L) (hJ : 0 ≤ J) :
    ∀ᶠ z in 𝓝 (S.op.base,U), ∀ X : Exterior Ω A E m,
      (∀ s j k, Passage S X z r L d J s j k) →
      ∃ b : Bundle A E m r S.r, (b.adjustment S.weights).fee ≤ fee S J ∧
      (∀ ω i, b.Represents S.mark i (X.source ω i) (X.base ω) (X.variation ω i) (X.test ω)) ∧
      ∀ (p : Law A) (v : Children A E m) (y : ℝ), 0 ≤ y → (∀ i, size (v i) ≤ y) →
        size (b.output S.weights (fun i => residue p (v i))) ≤
          (4*Bundle.cost A S.C (L^3 * price S D M α) α) * (width m:ℝ)^(Δ-d) * y := by
  filter_upwards [finish (Ω := Ω) (r := r) (L := L) (J := J) (d := d) S h hM hΔ hu]
    with z hz X hx
  have hc := mul_pos (pow_pos hL 3) (price_pos S D M α)
  obtain ⟨b,hb,he,hp⟩ := assemble S X hJ hc (fun s j k => hz X s j k (hx s j k))
  refine ⟨b,hb,he,fun p v y hy hv => ?_⟩
  have hh := hp (2*y) (fun i => residue p (v i))
    (fun i => (size_residue p _).trans (mul_le_mul_of_nonneg_left (hv i) zero_le_two))
  have := mesh_pos m
  exact (Bundle.bound_size hh S.positive hc (by positivity) h.nonneg h.summable).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Near
end
