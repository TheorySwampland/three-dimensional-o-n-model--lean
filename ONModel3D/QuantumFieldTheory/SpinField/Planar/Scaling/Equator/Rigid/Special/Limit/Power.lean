module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Comparison

/-! Arbitrarily long quiet intervals on the actual trajectory.
The supremum used for the energy is taken on the whole half-line. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Discrete (Raw signal vector signal_nonneg)
open Peak.Wall (Table Template)
open Speed (spacing exponential error exponential_nonneg exponential_le le_exponential)
open Mesh
open scoped Topology

variable {ν : Grid.Law} {α κ ξ t₀ K ρ : ℝ} {V : ℝ → Raw} {T : Template (signal V)}
  {t : ℕ → ℝ}

theorem lower_visit {b : ℝ → ℝ} {B : ℝ}
    (hn : ∀ᶠ t in atTop, 0 ≤ b t) (hb : ∀ᶠ t in atTop, b t ≤ B) :
    liminf b atTop = 0 ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (b ∘ t) atTop (𝓝 0) := by
  constructor
  · intro hz
    obtain ⟨t,hl,ht⟩ := exists_seq_tendsto_liminf (u := b)
      (isCoboundedUnder_ge_of_eventually_le atTop hb) ⟨0,hn⟩
    exact ⟨t,ht,hz ▸ hl⟩
  rintro ⟨t,ht,hl⟩
  exact (lower_iff hn hb).mpr fun ε hε => ht.frequently (hl.eventually_lt_const hε).frequently

variable (hν : IsFreeBoundaryState betaChi ν) (h : Table V T α κ ξ t₀ K)
  (j : Fin 3) (hj : ∀ s, T.X s = vector (spacing s) (V s) j)
include hν h

theorem envelope_zero (hρ : 0 < ρ) (ht : Tendsto t atTop atTop)
    (hz : Tendsto (signal V ∘ t) atTop (𝓝 0)) :
    Tendsto (exponential (signal V) t₀ ρ ∘ t) atTop (𝓝 0) := by
  refine Peak.tendsto_exponential hρ (fun _ _ => signal_nonneg ..) h.cap ?_
  rintro u ⟨D,hD⟩
  obtain ⟨C,_,hb⟩ := Quiet.block h (2*D)
  have hy : Tendsto (fun i => t i + u i) atTop atTop := tendsto_atTop_mono
    (fun i => add_le_add_right (abs_le.mp (hD i)).1 _) (tendsto_atTop_add_const_right atTop (-D) ht)
  have he : Tendsto (fun i => error (ξ/2) (t i + u i)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (half_pos h.power)).comp hy)
  have hu := ((shifts hν h ht hz (-D)).add he).const_mul C
  rw [add_zero,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => signal_nonneg ..) ?_
  filter_upwards [hy.eventually hb] with i hi
  exact hi _ (add_le_add_right (abs_le.mp (hD i)).1 _) (by linarith only [(abs_le.mp (hD i)).2])

include hj

theorem lower_speed_iff (hρ : 0 < ρ) :
    liminf (raw ν V j) atTop = 0 ↔ liminf (exponential (signal V) t₀ ρ) atTop = 0 := by
  obtain ⟨_,hB⟩ := raw_cap hν h j hj
  have hn : ∀ s ≥ t₀, 0 ≤ signal V s := fun _ _ => signal_nonneg ..
  rw [lower_visit (hB.mono fun _ hu => hu.1) (hB.mono fun _ hu => hu.2),
    lower_visit (b := exponential (signal V) t₀ ρ)
      (.of_forall (exponential_nonneg hρ.le hn h.cap))
      (.of_forall (exponential_le hρ.le hn h.cap))]
  constructor
  · rintro ⟨s,hs,hz⟩
    exact ⟨s,hs,envelope_zero hν h hρ hs (raw_zero hν h j hj hs hz)⟩
  rintro ⟨s,hs,hz⟩
  refine ⟨s,hs,signal_raw hν h j hj hs ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => signal_nonneg ..) ?_
  filter_upwards [hs.eventually_ge_atTop t₀] with i hi
  simpa only [sub_self,abs_zero,mul_zero,Real.exp_zero,one_mul] using!
    le_exponential hρ.le hn h.cap (s i) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
