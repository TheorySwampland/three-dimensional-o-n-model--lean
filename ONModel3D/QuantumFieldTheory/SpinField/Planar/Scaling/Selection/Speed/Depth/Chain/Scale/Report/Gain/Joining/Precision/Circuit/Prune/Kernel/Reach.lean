module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Link every observation to a branch of the original diagram, including a band inserted after an intermediate mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Critical Reference MeasureTheory Filter Finset
open Network Network.Flow
open Network.Flow.Mark (Book Leg token)
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Depth.Radial.Magnetic.Word
open Network.Diagram (Shape Chain Branch)
open Diagram.Forest (children)
open Product (clearance clearance_spec aperture aperture_bounds aperture_pos)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] {s : Shape} (b : Book κ) (F : Frame κ)
    (L : Mark.Space ℝ →ₗ[ℝ] ℝ) (D : Module.End ℝ (κ → ℝ)) (x : Diagram.Data s)
local notation "Λ" => b.labels F.ratio x
local notation "ε₀" => clearance b
local notation "a₀" => aperture b
local notation "Γ" => children F.protect F.ratio.val x univ
open Network.Diagram (center first last size positive)
open Product (probeSize guardedLayout Spot gapSpot gapSpacing guardRadius)
open Precision.Forest (Control)
variable {L₀ C K ρ γ T : ℝ} {R : Spot → Prop}

def Covered (R : Spot → Prop) : Prop :=
  ∀ (i : Branch s) (p : Spot),
    size F.ratio.val x (first i) ≤ probeSize b * p.R →
    radius (p.y - Diagram.center x (first i)) ≤ probeSize b * p.R →
    p.R ≤ F.protect * size F.ratio.val x (last i) →
    radius (p.y - Diagram.center x (first i)) ≤ F.protect * size F.ratio.val x (last i) → R p

variable {b F x}

theorem Covered.centered (hR : Covered b F x R) (i : Branch s) (p : Spot)
    (h : p.y = Diagram.center x (first i))
    (h₁ : size F.ratio.val x (first i) ≤ probeSize b * p.R)
    (h₂ : p.R ≤ F.protect * size F.ratio.val x (last i)) : R p := by
  have ht : radius (p.y - Diagram.center x (first i)) = 0 := by rw [h,sub_self]; simp [radius]
  exact hR i p h₁ (ht.le.trans ((positive F.ratio.property _ _).le.trans h₁)) h₂
    (ht.le.trans (p.start.le.trans h₂))

theorem Covered.gap (hR : Covered b F x R) (hc : Precision.Forest.Control F.protect F.ratio.val L₀ C K ρ γ)
    (ht : 100 ≤ T) (hB : T^32 ≤ F.ratio.val) (i : Chain s)
    {n : ℕ} (hn : n < s.2.2 i) (hr : 0 < guardRadius F.ratio.val L₀ x i n) :
    R (gapSpot ht (x.2 i).1 (gapSpacing ht hr)) := by
  apply hR.centered (.inr i) _ rfl
  have h₁ : 1 ≤ T := by linarith only [ht]
  have h₂ := Product.probeSize_large b
  · change (x.2 i).2.val * F.ratio.val^0 ≤
      probeSize b * (T * ((L₀ * (x.2 i).2.val * F.ratio.val^n)*T^8))
    rw [pow_zero,mul_one]
    have hu := (x.2 i).2.property
    refine le_trans (le_mul_of_one_le_left hu.le hc.radius) ?_
    refine le_trans (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hc.radius) hu.le) (one_le_pow₀ (n := n) F.ratio_ge)) ?_
    refine le_trans (le_mul_of_one_le_right hr.le (one_le_pow₀ (n := 8) h₁)) ?_
    have hp := mul_pos hr (pow_pos (zero_lt_one.trans_le h₁) 8)
    exact (le_mul_of_one_le_left hp.le h₁).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans h₁) hp.le) (by linarith only [h₂]))
  change T * (guardRadius F.ratio.val L₀ x i n*T^8) ≤
    F.protect * ((x.2 i).2.val * F.ratio.val^(s.2.2 i))
  have hv : T^9 ≤ F.ratio.val := (pow_le_pow_right₀
    (show 1 ≤ T by linarith only [ht]) (by decide : 9 ≤ 32)).trans hB
  have hp : L₀ ≤ F.protect := by linarith only [hc.radius,hc.margin]
  calc
    _ = guardRadius F.ratio.val L₀ x i n*T^9 := by ring
    _ ≤ guardRadius F.ratio.val L₀ x i n*F.ratio.val :=
      mul_le_mul_of_nonneg_left hv hr.le
    _ = L₀ * ((x.2 i).2.val * F.ratio.val^(n+1)) := by rw [guardRadius,pow_succ]; ring
    _ ≤ _ := mul_le_mul hp
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge hn) (x.2 i).2.property.le)
      (mul_pos (x.2 i).2.property (pow_pos F.ratio.property _)).le
      ((zero_le_one.trans hc.radius).trans hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
