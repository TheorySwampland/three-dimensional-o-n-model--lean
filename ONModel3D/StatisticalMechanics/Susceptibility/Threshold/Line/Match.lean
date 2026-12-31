module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Radial
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Result

/-! Use the first scalar line at the primary law of the chosen rows.
The rate is selected only after the primary has been extracted. A fixed
loss of levels in the inner wall bound is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal Filter
open Critical.Interaction hiding radius
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Backward Eigen)
open Uniqueness.Rank.Radial
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)
open Dose.Recovery (candidate)
open Infrared.Correlation (tick)
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℕ → Row E} {i k : ℕ → ℕ} {W : ℕ → E} {b : ℝ}

def Matched (R : ℕ → Row E) (i k : ℕ → ℕ) (W : ℕ → E) (b : ℝ) : Prop :=
  ∃ (q : ℝ) (p : Channel b q) (w : ℕ → p.F) (loss : ℕ) (l : Filter ℕ),
    1 < q ∧ Matches R i k W p w loss l

private theorem span_eq {x y : E} (hx : x ∈ ℝ ∙ y) (hn : ‖x‖ = 1) :
    ℝ ∙ y = ℝ ∙ x := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hc : c ≠ 0 := by
    intro h
    rw [h,zero_smul,norm_zero] at hn
    exact zero_ne_one hn
  exact (Submodule.span_singleton_smul_eq (M := E) (isUnit_iff_ne_zero.mpr hc) y).symm

namespace Radial

open Angular.Level (front)
open Dose.Leg (Magnetic)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {ρ : ℝ} {l : Filter ℕ} [l.NeBot]

theorem matched (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (hl : l ≤ atTop)
    (hb : b = (2:ℝ)^(candidate f Q))
    {Z : ℝ → Wall.Read.space Q (dimension f Q)} {e : Wall.Read.space Q (dimension f Q)}
    (hz : Backward (magneticExtension (normalizedKernel Q)) (dimension f Q) ρ Z)
    (hc : Z 1 ∈ Angular.Level.centered (normalizedKernel Q) (dimension f Q))
    (he : e ∈ Angular.Level.centered (normalizedKernel Q) (dimension f Q))
    (hu : ‖e‖ = 1)
    (hd : Eigen (magneticExtension (normalizedKernel Q)) (dimension f Q) (candidate f Q) e)
    (hn : Tendsto (fun n => ‖(R (i n)).P (k n) (W n)‖) l (𝓝 ‖Z 1‖))
    (hp : Tendsto (fun n =>
      ⟪(R (i n)).P (k n) (W n),(R (i n)).P (k n) (R (i n)).U⟫_ℝ / (R (i n)).D (k n))
        l (𝓝 ⟪Z 1,e⟫_ℝ))
    {loss : ℕ} (hbound : ∀ (m : ℕ) (c : ℝ),
      (∀ᶠ n in l, ‖(R (i n)).P (k n-(m+loss)) (W n)‖ ≤ c) → ‖Z (tick m)‖ ≤ c) :
    Matched R i k W b := by
  subst b
  obtain ⟨p,_,_⟩ := Primary.angular hν hS hf hQ
  obtain ⟨hm,hf',⟨a,ha,ha'⟩,_⟩ := Primary.line hν hS hf hQ p.geometry
  have hfront : front (normalizedKernel Q) (dimension f Q) a = ℝ ∙ e :=
    ha'.trans (span_eq (hf' ▸ (show e ∈ front _ _ (candidate f Q) from ⟨he,hd.band⟩)) hu)
  refine ⟨_,channel p hfront hm.nonneg ha hd hu,orbit Z,loss,l,gain_gt ha,
    inferInstance,hl,compatible p hfront hm.nonneg ha hd hu hz,?_,?_,?_⟩
  · change Tendsto _ _ (𝓝 ‖orbit Z 0‖)
    rwa [orbit_zero hc]
  · exact fun m c h => (orbit_le Z m).trans (hbound m c h)
  change Tendsto _ _ (𝓝 ⟪orbit Z 0,e⟫_ℝ)
  rwa [orbit_zero hc]

end Radial

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
