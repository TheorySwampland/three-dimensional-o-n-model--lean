module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Equality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Unit

/-! The real trace carries two colors. Integrating its two pointwise
responses at the unit magnetic window yields the full chord strength. -/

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

variable {H : Thermal.Infrared.Dipole}

theorem valid {X : Pulse} {b : ℝ} (ha : Active X.pair) (hs : X.supported b)
    (hb : 0 < b) (hb' : b < 1/8) : Valid (Correlation.block X.pair) := by
  have hr := (pulse_supported hs ha.admissible hb hb').1
  have hi (i : Fin 2) (x) (hx : x ∈ tsupport ⇑(Correlation.block X.pair i)) :
      x ∈ interior := by
    fin_cases i
    · exact hr.2 (0,0) hx
    exact hr.2 (0,1) hx
  refine ⟨fun i => ?_,fun i x hx => ?_,fun i j hij => ?_⟩
  · fin_cases i
    · exact ha.admissible.1.1
    exact ha.admissible.2.1
  · obtain ⟨hx₀,hx₁⟩ := hi i x hx
    rw [interaction_radius] at hx₀ hx₁
    exact ⟨fun h => by simp [h,radius] at hx₀,
      hx₁.trans (by norm_num)⟩
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact ha.disjoint
  · exact ha.disjoint.symm
  exact False.elim (hij rfl)

theorem trace (g : Geometry K Δ) (hg : Valid (Correlation.block H))
    (hx : ∀ z : Plane, Good z → ⟪x,Thermal.Dose.Neutral.Dipole.plain K Δ z⟫_ℝ =
       2 * radius (z 0 - z 1)^(e-2*Δ) * ⟪x,base K Δ⟫_ℝ) :
    (∑ i : Fin 2, ⟪x,window (magneticExtension K) Δ ![i,i] (Correlation.block H)⟫_ℝ) =
      2 * (∫ z : Plane, Outer.weight Δ e H z) * ⟪x,base K Δ⟫_ℝ := by
  let F (i : Fin 2) := fun z : Plane =>
    density H z • state (magneticExtension K) Δ ![i,i] z
  have hi (i : Fin 2) : Integrable (F i) := by
    simpa only [F,density_eq] using integrable g.conformal ![i,i] hg
  have he (i : Fin 2) : window (magneticExtension K) Δ ![i,i] (Correlation.block H) =
      ∫ z, F i z := by simp only [window,F,density_eq]
  simp_rw [he]
  rw [← inner_sum,← integral_finsetSum _ (fun i _ => hi i),
    ← integral_inner (integrable_finsetSum _ (fun i _ => hi i)),
    ← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [F,Fin.sum_univ_two,← smul_add,real_inner_smul_right,Outer.weight]
  by_cases hz : density H z = 0
  · rw [hz]
    ring
  have hm : Good z := hg.good (fun i => subset_tsupport _ (Function.mem_support.mpr
    (Finset.prod_ne_zero_iff.mp (by rwa [density_eq] :
      (∏ i, Correlation.block H i (z i)) ≠ 0) i (Finset.mem_univ _))))
  have h := hx z hm
  rw [Thermal.Dose.Neutral.Dipole.plain] at h
  rw [h]
  ring

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
