module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Power
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Choose the gap factor once. It is uniform over every subsequent
choice of collar, aspect ratio, point preparation, and refining filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Mixing (Between)
open Critical.Cut (box_subset)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}
  {A C d α : ℝ} {B K R G S T : ℕ}

private theorem grows {q : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hq : Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 s)) : Tendsto q atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (hq.pos_mul_atTop hs tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  exact div_mul_cancel₀ _ (by positivity)

private theorem spacing (R S B K n : ℕ) (e side : Bool) (j : ℕ) :
    let r := rings R (64*S) B K n e side
    box (8*(S*(2*r.L j))) ⊆ box (r.t (j+1)) := by
  intro r
  have he : r.t (j+1) = 64 * (S * (r.L j)) := by
    dsimp only [r,rings,series]
    rw [pow_succ]
    ring
  refine box_subset ?_
  rw [he,show S*(2*r.L j) = 2*(S*r.L j) by ring]
  omega

private theorem position (hB : 8 < B) (hK : 256 ≤ K) (hR : 4 ≤ R)
    (hG : 1 ≤ G) (e side : Bool) (j : ℕ) :
    ∃ s > (0:ℝ), Tendsto (fun n => ((rings R G B K n e side).L j : ℝ) / n)
      atTop (𝓝 s) := by
  obtain ⟨a,ha,h⟩ := SourceBounds.ratio hB hK e side
  refine ⟨(↑(R*((G*R)^j)) : ℝ) * a, by positivity, ?_⟩
  refine (h.const_mul (↑(R*((G*R)^j)) : ℝ)).congr fun n => ?_
  dsimp only [rings,series]
  rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_assoc]

private theorem stable (ha : SourceBounds l N P d A) (h : Decay l N P α d C)
    (hn : Tendsto N l atTop)
    (hm : Tendsto (fun i => ∫ σ, (P i).source σ ∂Wall.vacuum) l (𝓝 1))
    (hS : 4 ≤ S) (hT : 1 ≤ T)
    (hb : ∀ {r s : ℕ} {p : Wall.Pair},
      T ≤ r → S*r ≤ s → neighborhood p.A ⊆ box r → box (8*s) ⊆ p.D →
      1 - (1/1024)/4 ≤ (source p).real Set.univ → (source p).real Set.univ ≤ 2 →
      Mixing.Mirror p r s α d (max A C * A) → Mixing.Bound p (1/1024))
    (hB : 8 < B) (hK : 256 ≤ K) (hR : 4 ≤ R) (e side : Bool) (j : ℕ) :
    ∀ᶠ i in l, (rings R (64*S) B K (N i) e side).Bound (P i) j := by
  let q (n) := (rings R (64*S) B K n e side).L j
  obtain ⟨s, hs, hq⟩ := position hB hK hR (by omega : 1 ≤ 64*S) e side j
  have hlarge : ∀ᶠ i in l, T ≤ q (N i) :=
    ((grows hs hq).comp hn).eventually (eventually_ge_atTop T)
  filter_upwards [hlarge, h.mirror ha hn hs hq hS,
    hm.eventually_const_le (by norm_num : (1 : ℝ) - (1/1024)/4 < 1),
    hm.eventually_le_const (by norm_num : (1 : ℝ) < 2)]
    with i hi hmirror hl hu
  intro hp
  have hn' : neighborhood (box (q (N i))) ⊆ box (2 * q (N i)) :=
    (Critical.Activation.neighborhood_box _).trans (box_subset (by omega))
  rw [← total] at hl hu
  exact hb (p := hp.pair) (by omega : T ≤ 2 * q (N i)) le_rfl hn'
    (spacing R S B K (N i) e side j) hl hu (hmirror hp)

theorem gaps (ht : Current.BoundedTwist) (hα : 0 ≤ α) (hd : d < α) (A C : ℝ) :
    ∃ G : ℕ, 2 ≤ G ∧ ∀ {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}
      {R B K : ℕ}, 4 ≤ R → 8 < B → 256 ≤ K →
      SourceBounds l N P d A → Tendsto N l atTop →
      Tendsto (fun i => ∫ σ, (P i).source σ ∂Wall.vacuum) l (𝓝 1) →
      Decay l N P α d C → ∀ e, ∀ᶠ i in l, Mixed (P i) B K (N i) R G e := by
  obtain ⟨S,T,hS,hT,hb⟩ := Mixing.mix_of_mirror ht hα hd
    (le_max_left 0 (max A C * A)) (by norm_num : (0 : ℝ) < 1/1024)
  refine ⟨64*S,by omega,?_⟩
  intro ι l N P R B K hR hB hK ha hn hm h e
  have hM : 0 ≤ max A C * A :=
    mul_nonneg (ha.positive.le.trans (le_max_left ..)) ha.positive.le
  rw [max_eq_right hM] at hb
  have hall : ∀ᶠ i in l, ∀ side, ∀ j < 23,
      (rings R (64*S) B K (N i) e side).Bound (P i) j := by
    refine eventually_all.mpr fun side => ?_
    exact (eventually_all_finite (Set.finite_Iio 23)).mpr fun j _ =>
      stable ha h hn hm hS hT hb hB hK hR e side j
  filter_upwards [hall,ha.prepared hn hB hK hR (by omega : 1 ≤ 64*S) e,
    hm.eventually_const_le (by norm_num : (1 : ℝ) - 1/2048 < 1),
    hm.eventually_le_const (by norm_num : (1 : ℝ) < 2)] with i hi hp hl hu
  rw [← total] at hl hu
  exact mixed (by omega) (by omega) hp hl hu hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
