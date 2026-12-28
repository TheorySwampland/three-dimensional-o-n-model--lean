module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Leading

/-! Lowering once moves strictly below the detected thermal
energy. Induction then removes every translation of the two
endpoints without a primary assumption on the neutral state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
variable {v w : Point 2} {U : Tensor}

open NonGaussian.Pairing (WordBound)
open Crossing.Spectrum (partialWave)

variable {d e s : ℝ} {L : Bond.Line Q} (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
    (hw : WordBound Q) (hd : L.Dimension e) (hu : L.Dominates μ)

variable {x : Magnetic r.K Δ}
include h hw hd hu

theorem centered_zero (hx : Eigen (magneticExtension r.K) Δ d x) (hl : d < e)
    (hz : ⟪x,vacuum r.K Δ⟫_ℝ = 0) (hv : v ≠ 0) (hv' : radius v < 1/2) :
    ⟪x,plain r.K Δ ![v,-v]⟫_ℝ = 0 := by
  have hb : ⟪x,base r.K Δ⟫_ℝ = 0 := by
    rw [base,← shot_axis]
    exact below r h hw hd hu hx hl axis_unit
  have hp := half_pair r h hw hd hu hx hl.le hv hv'
  rw [hb,mul_zero,pairAt,traceAt,inner_sub_right,hz,sub_zero,real_inner_smul_right,
    Fin.sum_univ_two,radius_antipodal] at hp
  have hr := radius_pos hv
  exact (mul_eq_zero.mp hp).resolve_left (by positivity)

theorem translation (hx : Eigen (magneticExtension r.K) Δ d x) (hl : d ≤ e)
    (hv : v ≠ 0) (hv' : radius v < 1/3)
    (hs : ‖w‖ < 1/3) (hg : Good (shift ![v,-v] w)) :
    ⟪x,plain r.K Δ (shift ![v,-v] w)⟫_ℝ = ⟪x,plain r.K Δ ![v,-v]⟫_ℝ := by
  have hn : v ≠ -v := by
    intro hh
    have hz : (2:ℝ) • v = 0 := by rw [two_smul,← sub_neg_eq_add,← hh,sub_self]
    exact smul_ne_zero two_ne_zero hv hz
  have hb : ∀ i, radius (![v,-v] i) < 1/3 := by
    intro i
    fin_cases i
    · exact hv'
    exact (radius_neg v).trans_lt hv'
  have hz : Good (![v,-v] : Config 2 2) := by
    refine ⟨Matrix.injective_pair_iff_ne.mpr hn,?_,fun i => (hb i).trans (by norm_num)⟩
    intro i
    fin_cases i <;> simp [hv]
  obtain ⟨m,hm⟩ := exists_nat_gt d
  induction m generalizing d x w with
  | zero =>
    have hp := low_primary h.conformal h.bounded (transverse_bound h.conformal h.bounded)
      hx.band (by norm_num at hm; linarith only [hm])
    refine translate h hz hb hs hg fun i => ⟨0,?_,fun _ _ _ => inner_zero_left _⟩
    intro f
    rw [inner_zero_left,hp i f]
  | succ m ih =>
    refine translate h hz hb hs hg fun i => ?_
    obtain ⟨y,_,hy⟩ := band_lowers h.conformal h.bounded hx.band i
    have he := hy.eigen h.conformal h.bounded hx
    have hm' : d-1 < m := by push_cast at hm; linarith only [hm]
    have hl' : d-1 < e := by linarith only [hl]
    refine ⟨y,hy,fun u hs' hg' => ?_⟩
    rw [ih he hl'.le hs' hg' hm']
    exact centered_zero r h hw hd hu he hl' (lower_vacuum hy) hv (by linarith only [hv'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
