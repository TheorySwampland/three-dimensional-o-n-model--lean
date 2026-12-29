module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Measured
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Limits and lower limits of the unmodified scalar correlation.
Both may equally be taken at integer logarithmic times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Discrete (Raw signal vector)
open Peak.Wall (Table Template terminal)
open Speed (spacing)
open Mesh
open scoped Topology

variable {ν : Grid.Law} {α κ ξ t₀ K : ℝ} {V : ℝ → Raw} {T : Template (signal V)}

theorem lower_iff {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {b : ι → ℝ} {C : ℝ} (hn : ∀ᶠ t in atTop, 0 ≤ b t) (hb : ∀ᶠ t in atTop, b t ≤ C) :
    liminf b atTop = 0 ↔ ∀ ε > (0:ℝ), ∃ᶠ t in atTop, b t < ε := by
  have hu := isCoboundedUnder_ge_of_eventually_le atTop hb
  refine ⟨fun hz ε hε => frequently_lt_of_liminf_lt hu (hz.trans_lt hε),fun hf => ?_⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_) (le_liminf_of_le hu hn)
  exact fun ε hε => liminf_le_of_frequently_le ((hf ε hε).mono fun _ h => h.le) ⟨0,hn⟩

variable (hν : IsFreeBoundaryState betaChi ν) (h : Table V T α κ ξ t₀ K)
    (j : Fin 3) (hj : ∀ s, T.X s = vector (spacing s) (V s) j)
include hν h hj

theorem raw_cap : ∃ B : ℝ, ∀ᶠ t in atTop, raw ν V j t ∈ Set.Icc 0 B := by
  obtain ⟨C,hC,hshift⟩ := h.shift hν Current.bounded_twist
  let d := Real.log 16
  have hd : 0 < d := Real.log_pos (by norm_num)
  refine ⟨(C * Real.exp (4*d) * (K+1))^2,?_⟩
  filter_upwards [hshift d _ (half_pos h.power) (half_lt_self h.power),
    eventually_ge_atTop (t₀+d),eventually_ge_atTop (0:ℝ),raw_eq hν h j hj] with t hs ht ht₀ he
  have hx : |t-d-t| = d := by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hd]
  have hp := hs (t-d) hx.le t (sub_add_cancel _ _).le
  rw [sub_sub_cancel_left,mul_neg,neg_neg] at hp
  rw [he]
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (Shell.mirror_nonneg ..) (hp.trans ?_) 2⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add (h.cap _ (le_sub_iff_add_le.mpr ht)) (Speed.error_le_one ht₀ _))
    (mul_pos hC (Real.exp_pos _)).le

theorem integer_iff :
    Tendsto (raw ν V j) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => raw ν V j n) atTop (𝓝 0) := by
  refine ⟨fun hz => hz.comp tendsto_natCast_atTop_atTop, fun hz => ?_⟩
  have hs := grid_zero h (raw_zero hν h j hj tendsto_natCast_atTop_atTop hz)
  exact tendsto_of_seq_tendsto fun t ht => signal_raw hν h j hj ht (hs.comp ht)

theorem integer_lower_iff :
    liminf (raw ν V j) atTop = 0 ↔ liminf (fun n : ℕ => raw ν V j n) atTop = 0 := by
  obtain ⟨B,hB⟩ := raw_cap hν h j hj
  have hn := hB.mono fun _ ht => ht.1
  have hb := hB.mono fun _ ht => ht.2
  rw [lower_iff hn hb,lower_iff (b := fun n : ℕ => raw ν V j n)
    (tendsto_natCast_atTop_atTop.eventually hn)
    (tendsto_natCast_atTop_atTop.eventually hb)]
  refine ⟨fun hf ε hε => ?_,fun hf ε hε => tendsto_natCast_atTop_atTop.frequently (hf ε hε)⟩
  have hx (i : ℕ) : ∃ t : ℝ, i ≤ t ∧ 0 ≤ raw ν V j t ∧ raw ν V j t < 1 / ((i:ℝ)+1) := by
    obtain ⟨t,ht,ht',hz⟩ := ((hf (1/((i:ℝ)+1)) (by positivity)).and_eventually
      ((eventually_ge_atTop (i:ℝ)).and hn)).exists
    exact ⟨t,ht',hz,ht⟩
  choose t ht h₀ hz using hx
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hz' : Tendsto (raw ν V j ∘ t) atTop (𝓝 0) :=
    squeeze_zero h₀ (fun i => (hz i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hg := tendsto_nat_floor_atTop.comp ht'
  have hu := signal_raw hν h j hj (tendsto_natCast_atTop_atTop.comp hg)
    (grid_visit ht' hν h (raw_zero hν h j hj ht' hz'))
  exact hg.frequently (hu.eventually_lt_const hε).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
