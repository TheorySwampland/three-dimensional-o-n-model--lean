module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Summit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Equality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Heated

/-! Identify the actual projection seen by a shrinking source.
The positive insertion is tested after backward normalization, so an
arbitrary number of lower energies may remain in the original vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Dose.Leg
open Dose.Neutral (MatrixElement wedge)
open Dose.Leg.Insert (evenForm oddForm buffer)
open Dose.Neutral.Angular (step)
open scoped Topology InnerProductSpace

open Dose.Neutral.Dipole (base shot_axis)
open Channel (ground)
open Crossing (Spectrum)
open NonGaussian.Pairing (WordBound)
open Stress.Fusion.Odd (Full)

variable {K : Kernel 2} {Δ J d e p : ℝ} {x y : Dose.Leg.Magnetic K Δ}
    {t : ℕ → ℝ} {u : ℕ → Dose.Leg.Magnetic K Δ}

structure Source (h : Dose.Leg.Geometry K Δ) (e p : ℝ) (x : Dose.Leg.Magnetic K Δ)
    (J : ℝ) (t : ℕ → ℝ) (u : ℕ → Dose.Leg.Magnetic K Δ) : Prop where
  inverse : Inverse (magneticExtension K) Δ J p x t u
  neutral : ∀ k, u k ∈ Insert.neutral K Δ
  centered : ∀ k, ⟪u k,Dose.Neutral.Dipole.vacuum K Δ⟫_ℝ = 0
  test : ∀ (d : ℝ) y, Tendsto (fun k => (t k)^d • u k) atTop (𝓝 y) →
    Eigen (magneticExtension K) Δ d y → y ≠ 0 → Positive y ∧ Inserts d e y (ground h e)

variable {h : Dose.Leg.Geometry K Δ}

theorem Source.limit (hs : Source h e p x J t u)
    (hy : Summit (magneticExtension K) Δ x t u d y) :
    y ∈ Insert.neutral K Δ ∧ ⟪y,Dose.Neutral.Dipole.vacuum K Δ⟫_ℝ = 0 := by
  constructor
  · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hy.limit
      (Eventually.of_forall fun k => Submodule.smul_mem _ _ (hs.neutral k))
  refine tendsto_nhds_unique
    (hy.limit.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Dose.Neutral.Dipole.vacuum K Δ)))
    (tendsto_const_nhds.congr fun k => ?_)
  rw [real_inner_smul_left,hs.centered,mul_zero]

theorem ground_read (hx : x ∈ Stress.Insertion.Radial.Band (magneticExtension K) Δ e)
    (hf : Channel.Floor K Δ e) (he : 0 < e) :
    ⟪x,base K Δ⟫_ℝ = (1/2:ℝ)^e * ⟪x,ground h e⟫_ℝ := by
  have hh := Energy.cut_perp h.conformal h.bounded e
    (Dose.Neutral.Dipole.shot K Δ (1/2) Dose.Neutral.Dipole.unitAxis) x hx
  rw [inner_sub_right,sub_eq_zero,Channel.project h he hf (by norm_num) (by norm_num),
    real_inner_smul_right,shot_axis (by norm_num) (by norm_num)] at hh
  exact hh

variable {Q : FieldLaw 2}

theorem Source.exposed (hs : Source h e p x J t u)
    (hr : ∃ μ, ∃ r : Bond.Radial Q Δ μ, r.K = K ∧
      WordBound Q ∧ OrthogonalLaw (Q.map (fun ω => r.unit.val • ω)))
    (hu : Full K Δ) (hw : Spin.Sector (Infrared.Pair.centered K Δ))
    (hf : Channel.Floor K Δ e)
    (hb : FiniteDimensional ℝ (Stress.Insertion.Radial.Band (magneticExtension K) Δ (Δ+1)))
    (he : 1 ≤ e) (hp : p < e+1) (hp' : p < 3)
    (hm : ground h e ∈ Insert.neutral K Δ) (hz : ⟪ground h e,base K Δ⟫_ℝ ≠ 0) :
    x ∈ Stress.Insertion.Radial.Band (magneticExtension K) Δ e ∧
      (⟪x,ground h e⟫_ℝ = 0 → x = 0) := by
  by_cases hx : x = 0
  · exact ⟨hx.symm ▸ Submodule.zero_mem _,fun _ => hx⟩
  obtain ⟨μ,r,rfl,hw',ho⟩ := hr
  obtain ⟨d,hd,y,hy⟩ := hs.inverse.summit h.conformal h.bounded hx
  obtain ⟨hn,hc⟩ := hs.limit hy
  obtain ⟨hv,hi⟩ := hs.test d y hy.limit hy.eigen hy.nonzero
  have hg := Channel.ground_eigen h (one_pos.trans_le he) hf
  obtain ⟨rfl,hr⟩ := energy r h ho hw hf hw' hu hb he (hd.trans_lt hp) (hd.trans_lt hp')
    hy.eigen hn hc hv hy.nonzero hg hm hz hi
  refine ⟨hy.band,fun hh => ?_⟩
  rw [hs.inverse.pair h.conformal h.bounded hy hg] at hh
  rw [ground_read (h := h) hy.eigen.band hf (one_pos.trans_le he),hh,mul_zero] at hr
  exact (hr rfl).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
