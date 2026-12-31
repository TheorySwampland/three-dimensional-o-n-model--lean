module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp

/-! The terminal degree, rather than the exponent in the history bound,
controls the true inner wall. It is enough to approximate at each fixed
fraction of the reference scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter
open Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Thermal.Bond (Observable width)
open Thermal.Bond.Single.History.Moment (DX)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Read (space clock)
open Read.Word.Variable (Reader innerWall innerWall_norm)
open Read.Sharp (half)
open Thermal.Infrared.Correlation (tick tick_add tick_unit)
open scoped Topology

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ}
    {Δ ρ M d : ℝ} {t : Spacing}

theorem bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (ha : Compact.Input ν p u r X ρ M) (hs : t.val ≤ 1)
    {sc : Scales Q Δ} {x : space Q Δ} (hx : Reader ν hS f h.pos p sc (half t) X x)
    (hd : 0 < d) :
    ∀ᶠ i in p, DX ν (X i) (width t.val (u i)) / DX ν (X i) (width 1 (u i)) ≤ ‖x‖ + d := by
  obtain ⟨w,hw,_,hx'⟩ := hx
  rw [hx']
  filter_upwards [Read.Word.Variable.Sharp.upper hν hS hf h hk sc hw (ha.approximate hs) hd]
    with i hi
  exact (div_le_div_of_nonneg_right (Read.Word.Variable.Sharp.antitone hν (X i)
    (Read.Sharp.radius_le t _)) (norm_nonneg _)).trans hi

theorem dyadic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (ha : Compact.Input ν p u r X ρ M)
    {sc : Scales Q Δ} {Z : ℕ → space Q Δ} {y : space Q Δ}
    (hZ : ∀ j, Reader ν hS f h.pos p sc (clock j) X (Z j))
    (hy : Tendsto (fun j => (tick j)^d • Z j) atTop (𝓝 y)) :
    ∃ B > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in p,
      (tick j)^d * ‖innerWall ν (clock j) (u i) (X i)‖ ≤ B := by
  let a := (tick 4)^d
  have ha' : 0 < a := Real.rpow_pos_of_pos (tick_unit 4).1 _
  refine ⟨(‖y‖+1)/a+1,by positivity,?_⟩
  have hlate : Tendsto (fun j : ℕ => j+4) atTop atTop := tendsto_add_atTop_nat 4
  filter_upwards [hlate.eventually (hy.norm.eventually_le_const (lt_add_one _))] with j hj
  have hp := Real.rpow_pos_of_pos (tick_unit j).1 d
  have ht' : (tick j)^d * ‖Z (j+4)‖ ≤ (‖y‖+1)/a := by
    rw [le_div_iff₀ ha']
    change ‖(tick (j+4))^d • Z (j+4)‖ ≤ _ at hj
    rw [norm_smul_of_nonneg (Real.rpow_nonneg (tick_unit _).1.le _),tick_add,
      Real.mul_rpow (tick_unit _).1.le (tick_unit _).1.le] at hj
    exact (show (tick j)^d * ‖Z (j+4)‖ * a = (tick j)^d*a * ‖Z (j+4)‖ by ring).trans_le hj
  let t : Spacing := ⟨(clock j).val/8,div_pos (clock j).property (by norm_num)⟩
  have he : half t = clock (j+4) := by
    apply Subtype.ext
    change tick j/8/2 = tick (j+4)
    rw [tick_add]
    norm_num [tick]
    ring
  have hu : t.val ≤ 1 := by
    change tick j / 8 ≤ 1
    linarith only [(tick_unit j).2]
  have hx : Reader ν hS f h.pos p sc (half t) X (Z (j+4)) := he.symm ▸ hZ _
  filter_upwards [bound hν hS hf h hk ha hu hx (inv_pos.mpr hp), ha.norm_pos] with i hi hpos
  rw [innerWall_norm _ hpos]
  refine (mul_le_mul_of_nonneg_left hi hp.le).trans ?_
  rw [mul_add,mul_inv_cancel₀ hp.ne']
  exact add_le_add_left ht' _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
