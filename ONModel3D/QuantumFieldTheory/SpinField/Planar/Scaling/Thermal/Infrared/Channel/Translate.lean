module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Translate

/-! Centering and translating a singlet doublet against a whole low band.
The translation derivative lowers by one and has zero vacuum component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

open Dose.Neutral.Dipole (align move_shot plain pairAt traceAt lower_vacuum shift translate)
variable {v w : Point 2} {u : Magnetic K Δ} {p : ℝ} (h : Dose.Leg.Geometry K Δ)

include h

theorem Floor.direction (hf : Floor K Δ e) (hp : p < e) (hx : radius x = 1)
    (ht : 0 < t) (hu : t < 1) :
    shot K Δ t x ∈ (Radial.Band (magneticExtension K) Δ p)ᗮ := by
  obtain ⟨Q,hQ,hx',_⟩ := align (axis_unit.trans hx.symm)
  have hz := Energy.cut_zero h.conformal h.bounded (hf t ht hu p hp)
  have hr := Energy.cut_perp h.conformal h.bounded p (shot K Δ t x)
  rwa [← hx',← move_shot h hQ axis_unit ht hu,Energy.cut_frame h.conformal h.bounded p hQ,
    hz,map_zero,sub_zero,move_shot h hQ axis_unit ht hu,hx'] at hr

theorem Floor.perp (hf : Floor K Δ e) (hp : p < e) (hv : v ≠ 0) (hr : radius v < 1) :
    pairAt K Δ v (-v) ∈ (Radial.Band (magneticExtension K) Δ p)ᗮ := by
  have ha := radius_pos hv
  have hx : radius ((radius v)⁻¹ • v) = 1 := by
    rw [radius_smul (inv_pos.mpr ha).le,inv_mul_cancel₀ ha.ne']
  have hm := hf.direction h hp hx ha hr
  rwa [shot,smul_inv_smul₀ ha.ne'] at hm

theorem Floor.zero (hf : Floor K Δ e) (hp : p < e) (hv : v ≠ 0) (hr : radius v < 1)
    (hu : u ∈ Radial.Band (magneticExtension K) Δ p) (hz : ⟪u,vacuum K Δ⟫_ℝ = 0) :
    ⟪u,plain K Δ ![v,-v]⟫_ℝ = 0 := by
  have he := hf.perp h hp hv hr _ hu
  rw [pairAt,traceAt,inner_sub_right,hz,sub_zero,real_inner_smul_right,
    Fin.sum_univ_two,radius_antipodal] at he
  have ha := radius_pos hv
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem Floor.translate (hf : Floor K Δ e) (hp : p < e+1) (hv : v ≠ 0)
    (hr : radius v < 1/3) (hs : ‖w‖ < 1/3) (hg : Good (shift ![v,-v] w))
    (hu : u ∈ Radial.Band (magneticExtension K) Δ p) :
    ⟪u,plain K Δ (shift ![v,-v] w)⟫_ℝ = ⟪u,plain K Δ ![v,-v]⟫_ℝ := by
  have hb : ∀ i, radius (![v,-v] i) < 1/3 := by
    intro i
    fin_cases i
    · exact hr
    exact (radius_neg v).trans_lt hr
  have hz : Good (![v,-v] : Config 2 2) := by
    refine ⟨Matrix.injective_pair_iff_ne.mpr ?_,?_,fun i => (hb i).trans (by norm_num)⟩
    · intro he
      have hn : (2:ℝ) • v = 0 := by rw [two_smul,← sub_neg_eq_add,← he,sub_self]
      exact smul_ne_zero two_ne_zero hv hn
    intro i
    fin_cases i <;> simp [hv]
  obtain ⟨n,hn⟩ := exists_nat_gt p
  induction n generalizing p u w with
  | zero =>
    have hu' := low_primary h.conformal h.bounded (transverse_bound h.conformal h.bounded)
      hu (by norm_num at hn; linarith only [hn])
    refine Dose.Neutral.Dipole.translate h hz hb hs hg fun i =>
      ⟨0,?_,fun _ _ _ => inner_zero_left _⟩
    intro f
    rw [inner_zero_left,hu' i f]
  | succ n ih =>
    refine Dose.Neutral.Dipole.translate h hz hb hs hg fun i => ?_
    obtain ⟨y,hy,hl⟩ := band_lowers h.conformal h.bounded hu i
    have hn' : p-1 < n := by push_cast at hn; linarith only [hn]
    have hp' : p-1 < e := by linarith only [hp]
    refine ⟨y,hl,fun w' hs' hg' => ?_⟩
    rw [ih (by linarith only [hp']) hs' hg' hy hn']
    exact hf.zero h hp' hv (hr.trans (by norm_num)) hy (lower_vacuum hl)

theorem Floor.shifted (hf : Floor K Δ e) (hv : v ≠ 0)
    (hr : radius v < 1/3) (hs : ‖w‖ < 1/3) (hg : Good (shift ![v,-v] w)) :
    pairAt K Δ (v+w) (-v+w) - pairAt K Δ v (-v) ∈
      (Radial.Band (magneticExtension K) Δ e)ᗮ := by
  intro u hu
  have ht := hf.translate h (lt_add_one e) hv hr hs hg hu
  have hz : shift ![v,-v] w = ![v+w,-v+w] := by funext j; fin_cases j <;> rfl
  rw [hz,plain,plain] at ht
  simp only [pairAt,traceAt,Fin.sum_univ_two,add_sub_add_right_eq_sub,
    inner_sub_right,real_inner_smul_right,ht,sub_self]

theorem project_pair (h₀ : Pair.UnitVacuum K Δ) (hW : Spin.Sector (Pair.centered K Δ))
    (he : 1 ≤ e) (he' : e < 3) (hf : Floor K Δ e) (hv : v ≠ 0)
    (hr : radius v < 1/3) (hs : ‖w‖ < 1/3) (hg : Good (shift ![v,-v] w)) :
    Energy.cut h.conformal h.bounded e (pairAt K Δ (v+w) (-v+w)) =
      (radius v)^e • ground h e := by
  have ha := radius_pos hv
  have hx : radius ((radius v)⁻¹ • v) = 1 := by
    rw [radius_smul (inv_pos.mpr ha).le,inv_mul_cancel₀ ha.ne']
  have hh := Energy.cut_zero h.conformal h.bounded (hf.shifted h hv hr hs hg)
  rw [map_sub,sub_eq_zero] at hh
  rw [hh,← project_unit h ha (hr.trans (by norm_num)) h₀ hW he he' hf hx,
    shot,smul_inv_smul₀ ha.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
