module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Positive

/-! Only a strictly higher terminal mode must be tested across the
second center. A first-layer record uses the ordinary positive test
to fix its sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared hiding sample
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open Thermal.Bond.Single
open Stress.Multiple.Expansion.Window
open Thermal.Infrared.Correlation (Plane density density_eq Active)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

namespace Unit

open Thermal.Infrared.Correlation (tick)

theorem normalize (g : Geometry K Δ)
    (hh : ∃ μ, ∃ r : Thermal.Bond.Radial Q Δ μ, r.K = K ∧
      WordBound Q ∧ OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (hs : Spin.Sector (Thermal.Infrared.Pair.centered K Δ))
    (hf : Channel.Floor K Δ e) (hu : Full K Δ)
    (hb : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)))
    (he : 1 ≤ e) (hd : p < 3)
    (hg : ground g e ≠ 0)
    (hL : ∀ V : Magnetic K Δ, V ∈ Thermal.Dose.Leg.Insert.neutral K Δ → ⟪V,vacuum K Δ⟫_ℝ = 0 →
      V ∈ Band (magneticExtension K) Δ e → V ∈ ℝ ∙ ground g e)
    (hi : Inverse (magneticExtension K) Δ J p x tick u) (hn : ‖x‖ = 1)
    (hU : ∀ j, u j ∈ Thermal.Dose.Leg.Insert.neutral K Δ ∧ ⟪u j,vacuum K Δ⟫_ℝ = 0)
    (ht : ∀ d y, Summit (magneticExtension K) Δ x tick u d y → y ∈ Thermal.Dose.Leg.Insert.neutral K Δ →
      ⟪y,vacuum K Δ⟫_ℝ = 0 → Detected y ∧ PairPositive y)
    (hc : ∀ d y, Summit (magneticExtension K) Δ x tick u d y → y ∈ Thermal.Dose.Leg.Insert.neutral K Δ →
      ⟪y,vacuum K Δ⟫_ℝ = 0 → e < d → DipoleLaw K Δ d y → Inserts d e y (ground g e)) :
    Eigen (magneticExtension K) Δ e x ∧ ⟪x,vacuum K Δ⟫_ℝ = 0 ∧
      ⟪x,base K Δ⟫_ℝ = (1/2:ℝ)^e * ‖ground g e‖ := by
  obtain ⟨μ,r,rfl,hw,ho⟩ := hh
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  obtain ⟨d,hd',y,hy⟩ := hi.summit g.conformal g.bounded hx
  have hy₀ : y ∈ Thermal.Dose.Leg.Insert.neutral r.K Δ :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hy.limit
      (Eventually.of_forall fun j => Submodule.smul_mem _ _ (hU j).1)
  have hy₁ : ⟪y,vacuum r.K Δ⟫_ℝ = 0 := by
    refine tendsto_nhds_unique
      (hy.limit.inner (𝕜 := ℝ) (tendsto_const_nhds (x := vacuum r.K Δ)))
      (tendsto_const_nhds.congr fun j => ?_)
    rw [real_inner_smul_left,(hU j).2,mul_zero]
  obtain ⟨hv,hp⟩ := ht d y hy hy₀ hy₁
  obtain ⟨rfl,_⟩ := equal r g ho hs hf he (hd'.trans_lt hd) hy.eigen hy₀ hy₁ hv hp hy.nonzero
    hw hu hb (Wedge.Ground.pos g hg).ne' (hc d y hy hy₀ hy₁)
  have hx₀ := hU 0
  have hinit : u 0 = x := by
    have h := hi.restore 0
    simpa only [tick,pow_zero,inv_one,flow_one g.conformal g.bounded] using h
  rw [hinit] at hx₀
  obtain ⟨hx',ha⟩ := line g hf (one_pos.trans_le he) hi hy hp hy₁ hn
    (hL x hx₀.1 hx₀.2 hy.band)
  exact ⟨hx',hx₀.2,ha⟩

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
