module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Flip

/-! A supporting pair at a single energy cannot have two nonzero
dipole amplitudes. The charged determinant identity only needs the
vanishing of the two signs, with no separation of the two energies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

open Thermal.Dose.Neutral (Turns Dual Acute)
open Thermal.Dose.Neutral.Dipole (source_test source_fixed)
open Thermal.Dose.Leg (flip realSpan pole_real Balanced)
open Thermal.Infrared.Replica.Endpoint (column derivative)
open Thermal.Dose.Leg.Insert (neutral site site_ne site_inside)

variable (r : Thermal.Bond.Radial Q Δ μ) (g : Geometry r.K Δ)
    (ho : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (hs : Spin.Sector (Thermal.Infrared.Pair.centered r.K Δ))
    (hf : Channel.Floor r.K Δ e)
    (hw : WordBound Q) (hu : Full r.K Δ)
    (hb : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ (Δ+1)))
    (he : 1 ≤ e) (hd : e < 3)
include g ho hs hf hw hu hb he hd

theorem support_zero {v w : Magnetic r.K Δ}
    (hv : v ∈ neutral r.K Δ) (hw' : w ∈ neutral r.K Δ)
    (hv₀ : Eigen (magneticExtension r.K) Δ e v)
    (hw₀ : Eigen (magneticExtension r.K) Δ e w)
    (i : Fin 3) (hm : ∀ᶠ k in atTop, ∀ b,
      ⟪v,derivative (vacuum r.K Δ) (column r.K Δ i k b) w⟫_ℝ = 0) :
    ⟪v,base r.K Δ⟫_ℝ * ⟪w,base r.K Δ⟫_ℝ = 0 := by
  have hv' : DipoleLaw r.K Δ e v := Wedge.pair_law r g ho hs hf he (lt_add_one _) hd hv₀ hv
  have hw'' : DipoleLaw r.K Δ e w := Wedge.pair_law r g ho hs hf he (lt_add_one _) hd hw₀ hw'
  let Y := legs i e e v w
  have hr : ∀ j, Y j ∈ realSpan r.K Δ := by
    rintro (_ | b)
    · exact pole_real (site_ne _) (site_inside _)
    cases b
    · exact Thermal.Dose.Leg.Insert.real r g hw _ e hv
    exact Thermal.Dose.Leg.Insert.real r g hw _ e hw'
  have hz : ∀ j, Balanced (Thermal.Dose.Leg.pair i).2 (Y j) := by
    rintro (_ | b)
    · exact Thermal.Dose.Leg.Insert.balanced_site g (Thermal.Dose.Leg.pair_lt i).ne
    cases b
    · exact transverse r g hw hv' (Thermal.Dose.Leg.pair_lt i).ne
    exact transverse r g hw hw'' (Thermal.Dose.Leg.pair_lt i).ne
  have h₀ := one_pos.trans_le he
  refine Wedge.separate (Y := Y) (v := false) (w := true) g
    (by linarith only [r.lower]) (by linarith only [r.upper])
    (Wedge.Kernel.real_sector r ho g hu) hb rfl hr hz
    (responds r g hw hv' i) (responds r g hw hw'' i) h₀ h₀ ?_
  filter_upwards [hm] with k hk b
  rw [← Replica.Endpoint.value r g hw i e e k b v w,Replica.Endpoint.tangent,
    real_inner_smul_right,hk b,mul_zero]

theorem support_rank {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : ProperCone ℝ E} (ha : Acute C) (R : Turns C)
    (J : E →ₗᵢ[ℝ] Magnetic r.K Δ)
    (hj : ∀ i y, J (R.move i y) = flip r.K Δ i (J y))
    (hn : ∀ y, J y ∈ neutral r.K Δ)
    (hc : ∀ y, ⟪J y,vacuum r.K Δ⟫_ℝ = 0)
    (hE : ∀ y, Eigen (magneticExtension r.K) Δ e (J y))
    (hv : ∀ y, Dual C y → Detected (J y))
    (ht : ∀ i x y, Dual C x → y ∈ C → ⟪x,y⟫_ℝ = 0 →
      R.move i x = x → R.move i y = y → ∀ᶠ k in atTop, ∀ b,
      ⟪J x,derivative (vacuum r.K Δ) (column r.K Δ i k b) (J y)⟫_ℝ = 0) :
    Module.finrank ℝ E ≤ 1 := by
  refine R.rank ha (source_fixed g R J hj) ?_ ?_
  · intro x hx h₀
    rw [source_test]
    exact ((hv x hx).bounds g (Thermal.Dose.Neutral.Dipole.vacuum_unit r g)
      hs hf he (lt_add_one _) hd (hE x) (hc x) (fun hzero => h₀ (J.injective (hzero.trans (map_zero J).symm)))).2
  intro i x y hx hy hxy hi hj'
  rw [source_test,source_test]
  exact support_zero r g ho hs hf hw hu hb he hd (hn x) (hn y) (hE x) (hE y)
    i (ht i x y hx hy hxy hi hj')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
