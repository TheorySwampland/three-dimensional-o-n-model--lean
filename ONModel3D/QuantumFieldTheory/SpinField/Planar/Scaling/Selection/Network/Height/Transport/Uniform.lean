module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.System
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Choose the shell cost and the first dyadic separation before
choosing a physical grid. The active kernel, the packing constant
and the wall costs depend on none of the Hilbert space data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open MeasureTheory Filter StatisticalMechanics
open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Motion (Plates change_plane)
open Thermal.Exclusion.Delete.Exterior.Shell
open Thermal.Exclusion.Detection.Mixing (distance factor factor_mono factor_pos
  RegularHeat Local PositivePlane)
open Thermal.Exclusion.Detection.Positive.Cross (Frame stepped previous)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Compact (productControl)
open Selection.Threshold (Fiber)
open scoped Topology

def Uniform (M A : ℝ) (k : ℕ) : Prop :=
  ∀ {u : Filter ℕ} {P : Fiber.{0,0}} [CompleteSpace P.E] {C : Frame P u} {S : Motion P}
    {N : ℕ → ℕ}, Tendsto N u atTop → RegularHeat P → PositivePlane C → S.UnitStep →
    Plates C S N → Flux.Measured C S N M k →
    (∀ b > (0:ℝ), ∀ r : ℕ → ℕ, Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b) →
      Local C r (fun i => distance (r i) k)) → System C S N k A

theorem uniform {M : ℝ} (ht : Current.BoundedTwist) (hm : 0 ≤ M) :
    ∃ A > (0:ℝ), ∀ᶠ k in atTop, Uniform M A k := by
  obtain ⟨L,hL,hk⟩ := active
  let := area_finite
  obtain ⟨B,K,hg⟩ := Packing.geometry (by simp [QFTInfra.Foundation.Point]) area_le
    fraction_pos fraction_le
  obtain ⟨D,hD,hd⟩ := cost_inner ht
  obtain ⟨F,hF,hf⟩ := productControl NonGaussian.Threshold.free_at_chi ht
  refine ⟨2*D^2,by positivity,?_⟩
  have hpow : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_ge_atTop 3,hpow.eventually
    (eventually_ge_atTop (L * (max F D * M) * Packing.rate fraction B K)),
    Flux.factor_top.eventually_gt_atTop 120,Flux.factor_top.eventually Flow.ready]
    with k h₃ hb hρ hready
  intro u P _ C S N hn hh hp hu ha hs hl
  refine ⟨h₃,by positivity,hp,fun x _ hx => ha.step hn hh hu x hx,ha.double hn,?_,hl⟩
  intro b h₀ r hr p hq
  have h₉ : 9*b < factor k*b := mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by norm_num [factor] : 9 < factor 3) (factor_mono h₃)) h₀
  have h₂ : ∀ᶠ i in u, 2 ≤ r i := by
    filter_upwards [stepped h₀ (previous hn h₀ hr)] with i hi
    omega
  have h₈ : ∀ᶠ i in u, 8*r i < distance (r i) k := by
    filter_upwards [h₂] with i hi
    have := Nat.mul_le_mul_right (2*r i) (Nat.pow_le_pow_right (by decide : 0 < 2) h₃)
    unfold distance
    omega
  have hv : Motion.Shell Entry area C S N fraction M L k := by
    intro a ha' n hn' X U hU hx d x hdx
    obtain ⟨G,hG,hW,he⟩ := hs a ha' n hn' X U hU hx d x hdx
    have h : Measurements u X n (factor k) M ‖S.initial x‖ G :=
      ⟨hG.start,hG.sample,hW.ward ht hρ hready⟩
    have h₁ : 1 ≤ factor k := le_trans (by norm_num : (1:ℝ) ≤ 120) hρ.le
    refine ⟨extend G,h.variation (fun t ht s => hk _ h₁ t ht s area),?_⟩
    rwa [extend_eq empty_inside]
  have hmoves := (hv _ h₀ _ hr).moves ht hh (mul_pos (factor_pos _) h₀) h₂ h₈
  refine change_plane (hmoves.tested hf hF hd hD hg hm (div_nonneg hL.le
    (factor_pos k).le) ?_) ht hn h₀ h₉ hr (plate_limit hr k) hq
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (factor_pos k)]
  exact hb.trans_eq (by unfold factor; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
