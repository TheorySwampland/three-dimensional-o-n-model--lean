module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Remote
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction

/-! A single near-leg bound for the closed temperature interval.
The floor at a fixed radius and the marked first moment are both
uniform, so the sublinear induction closes before choosing the row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm
open NonGaussian.Threshold (betaChi_pos boxDensity)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Charge.Tail (radius)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Return (Active)
open scoped Topology

namespace Window

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i j m D : ℕ} {ρ Z : ℝ}

theorem first_bound (hρ : 0 ≤ ρ)
    (hm : Odd m) (hg : 3 < (3-ρ) * (m:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : Band),
      let ν := XY.freeState (β:ℝ)
      ∀ {i : ℕ} {S : Finset Site} {b : Site} {H Z : ℝ},
      S ⊆ box (2^i) → 0 < H → twoPoint ν b ≤ H → 1 ≤ Z →
      Input ν ρ i b S (Z*H) →
      ∑ x ∈ S, visitMoment ν x b ≤
        K * Z^(1/(m:ℝ)) * ((2:ℝ)^i)^3 * width ν ρ i * H := by
  obtain ⟨L,C,s⟩ := exists_scale hg
  obtain ⟨A,hA,ha⟩ := separated_charge hρ m 1
  let e := Critical.Drop.axial (XY.freeState (betaChi / 2)) 1 ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos betaChi_pos) _)
  let B := max A (1 / e^m)
  have hb : 0 < B := hA.trans_le (le_max_left _ _)
  have hc := s.pos
  refine ⟨2 * (1 + C * (L:ℝ)^((3-ρ)*m)) * B^(1/(m:ℝ)),by positivity,?_⟩
  intro β ν i S b H Z hs hh hb' hz hi
  have hν : Active ν := Active.band β
  have ht : 0 < Z := zero_lt_one.trans_le hz
  have hp := budget_pos hν ρ i
  have hw := width_pos hν ρ i
  have h₁ : 1 ≤ B * Z * budget ν ρ i ^ m := by
    refine le_trans ((div_le_iff₀ (pow_pos he m)).mp
      (show 1 / e ^ m ≤ B from le_max_right _ _)) ?_
    exact mul_le_mul (le_mul_of_one_le_right hb.le hz)
      (pow_le_pow_left₀ he.le ((Ratio.floor β.property le_rfl).trans
        (budget_floor ν ρ i)) _) (by positivity) (by positivity)
  have hβ := (in_band β.property).1.le
  have hv : Tendsto (fun n => XY.freeLaw β (box n)) atTop (𝓝 ν) :=
    XY.tendsto_freeLaw hβ eventually_subset_box
  refine le_of_tendsto (tendsto_finsetSum S fun x _ =>
    ((continuous_visitMoment x b).tendsto _).comp hv) ?_
  filter_upwards [eventually_subset_box (insert 0 (insert b S))] with n hn
  have ho : (0:Site) ∈ box n := hn (by simp)
  have hy : b ∈ box n := hn (by simp)
  have hS : S ⊆ box n := fun _ hx => hn (by simp [hx])
  have hcast : (↑(2^i:ℕ):ℝ) = (2:ℝ)^i := by push_cast; rfl
  have h₂ : 1 ≤ B * Z * (((↑(2^i:ℕ):ℝ)^ρ * width ν ρ i)^m) := by
    rw [hcast]; exact h₁
  have hx := finite_first hβ s ⟨0,ho⟩ ⟨b,hy⟩ rfl hS (by positivity) hs hm hh hw
    (mul_pos hb ht) h₂ hb' (by
      intro l hl hu X Y hX hY hS' hD
      have hu' := (ha β (ends hi) l hl (by simpa using hu)).1 X Y hX hY hS' hD
      refine hu'.trans ?_
      rw [hcast]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show A ≤ B from le_max_left _ _) (pow_nonneg hp.le m))
          (show 0 ≤ ((l:ℝ)^(-ρ))^m by positivity)) (mul_nonneg ht.le hh.le)).trans_eq ?_
      unfold budget
      ring)
  refine hx.trans_eq ?_
  rw [Real.mul_rpow hb.le ht.le,hcast]
  ring

private theorem initial (hν : Active ν) (hi : i ≤ j)
    (hZ : 2*factor / amplitude ν (2^j) ≤ Z) (ρ : ℝ) : Control ν ρ i Z := by
  intro u v _ hv
  have hD : 0 < radius v := Nat.cast_pos (α := ℝ) |>.mp (by
    rw [cast_radius]; exact lt_of_lt_of_le (by positivity) hv)
  have hu : twoPoint ν u ≤ 1 := (le_abs_self _).trans (abs_spinTwoPoint_le_one ν _)
  have ht := Return.Label.point_upper hν 0 0 u v
  rw [sub_zero,sub_zero] at ht
  have hh : fourPoint ν 0 0 u v ≤ 2 * twoPoint ν v := by
    linarith only [ht,mul_le_mul_of_nonneg_right hu (hν.twoPoint_nonneg v)]
  have he : amplitude ν (2^j) ≤ width ν ρ i :=
    (hν.amplitude_antitone (Nat.pow_le_pow_right (by decide) hi)).trans
      (Long.Range.self_le_dyadicWeight ..)
  have hp := hν.amplitude_pos (2^j)
  have hf := factor_pos
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have ha := ((div_le_iff₀ hp).mp hZ).trans (mul_le_mul_of_nonneg_left he hz.le)
  calc
    _ ≤ 2 * (factor * boxDensity ν (radius v)) := hh.trans
      (mul_le_mul_of_nonneg_left (point_near hν hD (by rw [cast_radius]; linarith [norm_nonneg v]))
        (by norm_num))
    _ = 2 * factor * boxDensity ν (radius v) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ha (density_pos hν hD).le).trans_eq (by ring)

private theorem comparable (hν : Active ν)
    (hZ : 8 * 32^ρ * (pointDecayConstant * 64^3) ≤ Z) (hi : 5 ≤ i)
    {u v : Site} (hu : (2:ℝ)^i ≤ ‖u‖) (hv : (2:ℝ)^i ≤ ‖v‖)
    (hD : 0 < D) (hd : (D:ℝ) ≤ 64*(2:ℝ)^i) :
    fourPoint ν 0 0 u v ≤ Z * boxDensity ν D * width ν ρ i := by
  have hb (x : Site) (h : (2:ℝ)^i ≤ ‖x‖) :
      twoPoint ν x ≤ pointDecayConstant * 64^3 * boxDensity ν D := by
    have := point_density hν hD (by decide : 0 < 64) (z := x)
      (by rw [Nat.cast_ofNat]; linarith only [h,hd])
    simpa using this
  have hw := width_pos hν ρ i
  have hx := density_pos hν hD
  have ht := local_estimate hν hi (by linarith [norm_nonneg u] : (2:ℝ)^i ≤ 8*‖u‖)
    (by linarith [norm_nonneg v] : (2:ℝ)^i ≤ 8*‖v‖) ρ
  refine (ht.trans (mul_le_mul_of_nonneg_left (add_le_add (hb u hu) (hb v hv))
    (by positivity))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hZ hx.le) hw.le)

theorem uniform (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ β : Band, ∀ i, Control (XY.freeState β) ρ i Z := by
  obtain ⟨m,hm,hm',_,hg⟩ := exists_order hρ' 1
  obtain ⟨K,hK,hh⟩ := first_bound hρ hm hg
  obtain ⟨c,hc,hs⟩ := inner_volume
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hs.and (eventually_ge_atTop 5))
  let e := Critical.Drop.axial (XY.freeState (betaChi / 2)) (2^j) ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos betaChi_pos) _)
  obtain ⟨Z,hZ,ha,hb,hf⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (2*factor / e)).and
    ((eventually_ge_atTop (8 * 32^ρ * (pointDecayConstant * 64^3))).and
      (NearLeg.feedback hm' (32 * 32^ρ * factor) (160^3*K*factor/c))))).exists
  refine ⟨Z,hZ,fun β i => ?_⟩
  have hν := Active.band β
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases le_total i j with hij|hji
    · exact initial hν hij ((div_le_div_of_nonneg_left
        (mul_nonneg two_pos.le factor_pos.le) he (Ratio.floor β.property le_rfl)).trans ha) ρ
    obtain ⟨⟨S,hS,h⟩,hi⟩ := hj i hji
    intro u v hu hv
    have hD : 0 < radius v := Nat.cast_pos (α := ℝ) |>.mp (by
      rw [cast_radius]; exact lt_of_lt_of_le (by positivity) hv)
    rcases le_total (radius v:ℝ) (64*(2:ℝ)^i) with hd|hd
    · exact comparable hν hb hi hu hv hD hd
    obtain ⟨p,q,hp,hq,he⟩ := orient hν u v (cast_radius v).symm
    rw [he]
    exact (remote_bound hν hK (hh β) hc hi hS h hZ ih hD hd (hp.symm ▸ hu : (2:ℝ)^i ≤ ‖p‖) hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (density_pos hν hD).le)
        (width_pos hν ρ i).le)

end Window

theorem control {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i,
      Control (XY.freeState β) ρ i Z := by
  obtain ⟨Z,hZ,h⟩ := Window.uniform hρ hρ'
  exact ⟨Z,hZ,fun β hb => h ⟨β,hb⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio
