module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Prepare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior

/-! A marked pair suffices for the lower bound on the reflected
square. Pass to the law only at the central marked tail, and then
let the gap grow along its marked inward returns. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Collision Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Return (Schedule Family Pair Snapshot Path normalized rowUnit rowUnit_eq mesh_step)
open Collision.Fusion (step A near far mass mass_pos weight_window near_concentrates
  far_concentrates window_estimate Slope)
open Decay.Flat (mesh)
open FirstZero.Return (Tail shift_down)
open FirstZero.Orbit (Cycle unitReading)
open IntegerCharge.Growth.Return (Visits)
open Reheat (profile)
open scoped Topology

variable {D c C α B : ℝ} {s : Schedule D} {E : Set ℕ} {F : Tail → FieldLaw 2}
    {q : Cycle} {ρ : Slope}

theorem History.axis (h : History s E α B) (hα : 0 < α) (hB : 0 < B) :
    ∃ c > (0:ℝ), Axis s E c := by
  obtain ⟨N,c,_,hc,he⟩ := Record.Axis.restricted_lower
    (show 1 ≤ 1+α from le_add_of_nonneg_right hα.le) hB
  refine ⟨c,hc,?_⟩
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp s.grows
  filter_upwards [h, ht.eventually_ge_atTop N] with k hk hu hE
  exact he (free_regular (in_band (s.b k).property)) hu (hk hE)

private theorem row_unit {β : Band} {j : ℕ}
    (hd : c * A (XY.freeState β) (2^(j+2)) ≤ g β (j+2)) :
    c / pointDecayConstant ≤ (rowUnit β (step j)).val^2 * A (XY.freeState β) (2^j) := by
  have hs := free_regular (in_band β.property)
  have h := hd.trans
    ((hs.axial_antitone (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j 2))).trans
      (Record.Axis.regular_upper hs (one_le_pow₀ one_le_two)))
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (rowUnit β (mesh (j+2))).val)
  rw [mul_left_comm,rowUnit_eq,mul_one,mul_left_comm,mesh_step] at hh
  exact (div_le_iff₀' pointDecayConstant_pos).mpr hh

theorem window_lower (D : ℝ) (ρ : Slope) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop, ∀ (β : Band) (d : ℕ), Pair D ρ C β i (i+d) →
      c * A (XY.freeState β) (2^(i+d+2)) ≤ g β (i+d+2) →
        ε ≤ repeated (row β (i+d+2)) 2 (near d) (far d) := by
  obtain ⟨b,hb,hh⟩ := Return.two_scale (Return.patch D ρ) (Return.triple D ρ) C hC
  have hp := pointDecayConstant_pos
  have hm := mass_pos
  refine ⟨b * (c / pointDecayConstant)^2 / mass^4, by positivity, ?_⟩
  filter_upwards [hh] with i hi β d h hd
  let S : LatticeFamily := latticeField (fun _ => ⟨1, zero_lt_one⟩)
  have hS : IsRawField S := isLatticeField _
  have he : law (XY.freeState β) S (rowUnit β) (step (i+d)) = row β (i+d+2) := by
    change _ = (XY.freeState β).map (latticeField (rowUnit β) (mesh (i+d+2)))
    rw [← (lattice_scaled hS (rowUnit β)).eq_latticeField, mesh_step]
    rfl
  rw [← he]
  exact window_estimate hS hb (div_pos hc hp) (row_unit hd)
    (hi β (i+d) h _ (weight_window (by positivity)))

/-- A uniform reflected-square comparison on the two marked endpoints.
The start of the comparison may depend on their fixed gap. -/
def Square (s : Schedule D) (E : Set ℕ) (ε : ℝ) : Prop :=
  ∀ d : ℕ, 10 ≤ d → ∀ᶠ k in atTop, k ∈ E → k-d ∈ E →
    ε ≤ repeated (s.field k) 2 (near d) (far d)

theorem Pairs.square (h : Pairs s E ρ C) (hc : 0 < c) (hd : Axis s E c)
    (hC : 1 ≤ C) : ∃ ε > (0:ℝ), Square s E ε := by
  obtain ⟨ε,hε,hw⟩ := window_lower D ρ hc hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  refine ⟨ε,hε,fun d hd' => ?_⟩
  filter_upwards [h d hd',hd,s.grows.eventually_ge_atTop (N+d+2)] with k hk hβ hk' he he'
  let i := s.u k - 2 - d
  have ha : i + d + 2 = s.u k := by unfold i; omega
  have hj : i + d = s.u k - 2 := by omega
  have hw := hN i (by omega) (s.b k) d (hj.symm ▸ hk he he') (ha.symm ▸ hβ he)
  rw [ha] at hw
  exact hw

variable {ε : ℝ}

theorem Square.inward (h : Square s E ε) (hF : Family s F) (he : Visits E q) :
    ∀ᶠ d in (q.inward.val : Filter ℕ), ε ≤ repeated (F q.main) 2 (near d) (far d) := by
  filter_upwards [he.inward,(eventually_ge_atTop 10).filter_mono q.inward.property] with d hE hd
  have hm : ∀ᶠ k in (q.main.val : Filter ℕ), k ∈ E := he.centre
  have hb : ∀ᶠ k in (q.main.val : Filter ℕ), k-d ∈ E := by
    change E ∈ (FirstZero.Return.shift.symm^[d] q.main).val at hE
    rw [shift_down] at hE
    exact hE
  have ht := (Complex.continuous_re.tendsto _).comp
    (Collision.tendsto_moment (hF.limit q.main) [near d, near d] [far d, far d])
  refine ge_of_tendsto ht ?_
  filter_upwards [hm,hb,(h d hd).filter_mono q.main.property] with k hk hk' hp
  exact hp hk hk'

theorem Square.second (h : Square s E ε) (hε : 0 < ε) (hF : Family s F) (he : Visits E q)
    (hp : 0 < profile (F q.main) 1) {ν : Path} {S : LatticeFamily} {z : UnitFn} {U : Tail}
    (hs : Snapshot ν S z (normalized (F q.main)) U) :
    0 < unitReading (normalized (F q.main)) 2 := by
  let t := (Real.sqrt (profile (F q.main) 1))⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have htgt : Fusion.target = Pole.tip := by
    funext i
    by_cases hi : i = 0 <;> simp [Fusion.target,Pole.tip_coord,hi]
  have hu := hs.repeat_reading 2 Pole.tip_ne_zero.symm _ _ near_concentrates
    (htgt ▸ far_concentrates)
  refine (mul_pos (pow_pos ht 4) hε).trans_le
    (ge_of_tendsto (hu.mono_left q.inward.property) ?_)
  filter_upwards [h.inward hF he] with j hj
  simp only [normalized,repeated,moment_map_smul,List.length_replicate,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left hj (pow_pos ht 4).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
