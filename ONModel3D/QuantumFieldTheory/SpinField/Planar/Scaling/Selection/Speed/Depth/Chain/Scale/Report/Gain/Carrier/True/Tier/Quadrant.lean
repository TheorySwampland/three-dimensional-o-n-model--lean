module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Stable
import ONModel3D.StatisticalMechanics.ExternalField.Limit.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moved corner combinations of a stable family add up, for growing
corners, to the value of the family on the whole lattice and three unit
shift differences of slim vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter Function MeasureTheory Reference
open StatisticalMechanics (eventually_subset_box)
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Real (exp)
open Recovery.Layer.Band (domain)
open StatisticalMechanics.ExternalField (length)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A}
    {hp : ∀ S x, 0 < entries p S x} {k : ℕ} {c C d D : ℝ} {X : Finset Site → Hilbert p}

private theorem Stable.norm_close (h : Stable hp k c C d D X) (hk : 2 ≤ k) {U U' : Finset Site} {n : ℕ}
    (hU : domain n ∩ U = domain n ∩ U') (h₀ : (0:Site) ∈ U ↔ (0:Site) ∈ U') :
    ‖X U - X U'‖ ≤ C*exp (-(c*n)) :=
  (Meet.Reading.Orbit.Moment.two_le hk (h.pair (by omega) U U')).trans (h.close U U' n hU h₀)

private theorem cells_agree {w a b : Site} {N : ℕ} (ha : ∀ i, (N:ℤ) ≤ a i) (hb : ∀ i, (N:ℤ) ≤ b i) :
    domain (N+4) ∩ cells w a = domain (N+4) ∩ cells w b ∧ ((0:Site) ∈ cells w a ↔ (0:Site) ∈ cells w b) := by
  have h (u : Site) (hu : u ∈ box N) : u ∈ cells w a ↔ u ∈ cells w b := by
    rw [mem_cells,mem_cells]
    refine forall_congr' fun i => and_congr_right fun _ => ?_
    have h₁ := (box_mem_iff _ _).mp hu i
    have h₂ := ha i
    have h₃ := hb i
    constructor <;> intro _ <;> omega
  refine ⟨?_,h 0 (by simp [box,Fintype.mem_piFinset])⟩
  ext u
  rw [mem_inter,mem_inter]
  exact and_congr_right fun hu => h u hu

private theorem decay_zero {c : ℝ} (hc : 0 < c) (C : ℝ) : Tendsto (fun N : ℕ => C*exp (-(c*N))) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => c*(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hc
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul C

private theorem weaken (hc : 0 < c) (hC : 0 ≤ C) (N : ℕ) : C*exp (-(c*(N+4 : ℕ))) ≤ C*exp (-(c*N)) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  push_cast
  linarith only [hc]

/-- The value on a quadrant. -/
private theorem quadrant (h : Stable hp k c C d D X) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C) (w : Site) :
    ∃ V, Tendsto (fun M : ℕ => X (cells w fun _ => (M:ℤ))) atTop (𝓝 V) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun N : ℕ => C*exp (-(c*N))) ?_ (decay_zero hc C))
  intro n m N hn hm
  rw [dist_eq_norm]
  obtain ⟨h₁,h₂⟩ := cells_agree (w := w) (a := fun _ => (n:ℤ)) (b := fun _ => (m:ℤ)) (N := N)
    (fun _ => by exact_mod_cast hn) fun _ => by exact_mod_cast hm
  exact (h.norm_close hk h₁ h₂).trans (weaken hc hC N)

/-- The value on the whole lattice. -/
theorem Stable.whole (h : Stable hp k c C d D X) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ Z, Tendsto (fun M : ℕ => X (box M)) atTop (𝓝 Z) ∧ Slim hp k d D Z ∧ ∀ N : ℕ,
      MemLp (Z - X (box N) : Hilbert p) k p.toMeasure ∧
        lpNorm (Z - X (box N) : Hilbert p) k p.toMeasure ≤ C*exp (-(c*N)) := by
  have hb {n N : ℕ} (hn : N ≤ n) : domain (N+4) ∩ box n = domain (N+4) ∩ box N ∧
      ((0:Site) ∈ box n ↔ (0:Site) ∈ box N) := by
    have h₁ : domain (N+4) ∩ box n = box N := inter_eq_left.mpr (Critical.Cut.box_subset hn)
    have h₂ : domain (N+4) ∩ box N = box N := inter_self _
    exact ⟨h₁.trans h₂.symm,iff_of_true (by simp [box,Fintype.mem_piFinset]) (by simp [box,Fintype.mem_piFinset])⟩
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (s := fun M : ℕ => X (box M))
    (fun N : ℕ => C*exp (-(c*N))) (fun n m N hn hm => by
      rw [dist_eq_norm]
      exact (h.norm_close hk ((hb hn).1.trans (hb hm).1.symm) ((hb hn).2.trans (hb hm).2.symm)).trans
        (weaken hc hC N)) (decay_zero hc C))
  refine ⟨Z,hZ,Slim.limit (by omega) hZ (.of_forall fun M => h.slim _),fun N => ?_⟩
  refine limit_moment (by positivity) (hZ.sub_const (X (box N))) (eventually_atTop.mpr ⟨N,fun n hn => ?_⟩)
  exact ⟨h.pair (by omega) _ _,(h.close _ _ (N+4) (hb hn).1 (hb hn).2).trans (weaken hc hC N)⟩

private theorem box_atTop : Tendsto (fun N : ℕ => box N) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ => Critical.Cut.box_subset) fun x => by
    obtain ⟨n,hn⟩ := (eventually_subset_box {x}).exists
    exact ⟨n,hn (mem_singleton_self x)⟩

/-- The limit of the moved corner combinations. -/
theorem corner_limit {c C d D : ℝ} (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) (hD : 0 ≤ D) :
    ∃ d' > (0:ℝ), ∃ D' > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} {hp : ∀ S x, 0 < entries p S x} (hh : Homogeneous p) {k : ℕ} {X : Finset Site → Hilbert p},
      2 ≤ k → Stable hp k c C d D X → ∀ Z, Tendsto (fun M : ℕ => X (box M)) atTop (𝓝 Z) →
      ∃ B : Fin 3 → Hilbert p, (∀ j, Slim hp k d' D' (B j)) ∧
        Tendsto (fun R : ℕ => ∑ v ∈ cells 0 fun _ => (R:ℤ), translate hh v (crest X R v)) atTop
          (𝓝 (Z + ∑ j, (translate hh (Pi.single j 1) (B j) - B j))) := by
  let d' := min (d/2) (c/12)
  have hd' : 0 < d' := lt_min (by positivity) (by positivity)
  obtain ⟨C₁,hC₁,hglide⟩ := glide (c := c/6) hd' (by linarith only [min_le_right (d/2) (c/12)])
  let E := 2*(4*C+8*D)
  have hE : 0 < E := by positivity
  refine ⟨d',hd',C₁*E,by positivity,?_⟩
  intro A _ _ _ p hp hh k X hk h Z hZ
  have hk' : 1 ≤ k := by omega
  have hg : Summable fun v : Site => E*exp (-(c/6*length v)) :=
    (QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit.summable_exp_length (by positivity)).mul_left E
  choose W hW using quadrant h hk hc hC.le
  let Y (v : Site) : Hilbert p := ∑ g : Fin 3 → Bool, sign g • W (step g - v)
  have hWoff {w : Site} (hw : ∃ j, 0 < w j) : W w = 0 := by
    refine tendsto_nhds_unique (hW w) (tendsto_const_nhds.congr fun M => (h.off _ fun h₀ => ?_).symm)
    obtain ⟨j,hj⟩ := hw
    exact absurd (mem_cells.mp h₀ j).1 (not_le.mpr hj)
  have hYoff (v : Site) (hv : ∃ j, v j < 0) : Y v = 0 := by
    obtain ⟨j,hj⟩ := hv
    refine sum_eq_zero fun g _ => ?_
    rw [hWoff ⟨j,?_⟩,smul_zero]
    have : 0 ≤ step g j := by unfold step; split_ifs <;> norm_num
    rw [Pi.sub_apply]
    omega
  have hlim (v : Site) : Tendsto (fun R => crest X R v) atTop (𝓝 (Y v)) := by
    refine tendsto_finsetSum _ fun g _ => Tendsto.const_smul ?_ (sign g)
    let l := ∑ i, (v i).natAbs
    have hl (i : Fin 3) : v i ≤ l := by
      have h₁ : (v i).natAbs ≤ l := single_le_sum (f := fun i => (v i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have h₁ : Tendsto (fun R : ℕ => X (seen R v g) - X (cells (step g - v) fun _ => (R:ℤ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨2*l,fun R hR => ?_⟩)
        (decay_zero (show 0 < c/2 by positivity) C)
      obtain ⟨e₁,e₂⟩ := cells_agree (w := step g - v) (a := (fun _ => (R:ℤ)) - v) (b := fun _ => (R:ℤ)) (N := R-l)
        (fun i => by have := hl i; rw [Pi.sub_apply]; omega) fun i => by omega
      refine (h.norm_close hk e₁ e₂).trans ((weaken hc hC.le _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) hC.le))
      have h₂ : (R:ℝ) ≤ 2*(R-l : ℕ) := by exact_mod_cast (show R ≤ 2*(R-l) by omega)
      have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ c/2)
      linarith only [this]
    simpa using h₁.add (hW (step g - v))
  have hY (v : Site) : Slim hp k d' (E*exp (-(c/6*length v))) (Y v) := by
    by_cases hv : ∃ j, v j < 0
    · rw [hYoff v hv]
      exact Slim.zero.mono le_rfl (by positivity)
    · push Not at hv
      exact (Slim.limit hk' (hlim v) (.of_forall fun R => crest_slim h hk' hc hC.le hv)).mono
        (min_le_left _ _) le_rfl
  obtain ⟨B,hB,hs⟩ := hglide hh hk hY hYoff
  refine ⟨B,hB,?_⟩
  have hnorm {V : Hilbert p} {a : ℝ} (hV : Slim hp k d' a V) : ‖V‖ ≤ a :=
    (Meet.Reading.Orbit.Moment.two_le hk hV.whole.1).trans hV.whole.2
  have hYs : Summable Y := Summable.of_norm_bounded hg fun v => hnorm (hY v)
  have hZY : ∑' v, Y v = Z := by
    have e₁ (N : ℕ) : ∑ v ∈ box N, Y v = W fun _ => -(N:ℤ) := by
      refine ext_inner_left ℝ fun x => ?_
      have e₂ := corners_sum N (fun w => ⟪x,W w⟫) fun u hu => by
        obtain ⟨j,hj⟩ := hu
        rw [hWoff ⟨j,by omega⟩,inner_zero_right]
      rw [← e₂,inner_sum]
      refine sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => ?_) (fun v hv => ?_) (fun v _ => neg_neg v)
        (fun v _ => neg_neg v) fun v _ => ?_
      · exact (box_mem_iff _ _).mpr fun i => by
          have := (box_mem_iff _ _).mp hv i
          rw [Pi.neg_apply]
          omega
      · exact (box_mem_iff _ _).mpr fun i => by
          have := (box_mem_iff _ _).mp hv i
          rw [Pi.neg_apply]
          omega
      · simp only [Y,corners,inner_sum,inner_smul_right]
        exact sum_congr rfl fun g _ => by rw [sub_eq_neg_add]
    have e₃ : Tendsto (fun N : ℕ => W (fun _ => -(N:ℤ)) - X (box N)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) (decay_zero hc C)
      refine le_of_tendsto ((hW _).sub_const (X (box N))).norm (eventually_atTop.mpr ⟨N,fun M hM => ?_⟩)
      have e₄ : box N = cells (fun _ => -(N:ℤ)) fun _ => (N:ℤ) := rfl
      obtain ⟨e₅,e₆⟩ := cells_agree (w := fun _ => -(N:ℤ)) (a := fun _ => (M:ℤ)) (b := fun _ => (N:ℤ)) (N := N)
        (fun _ => by exact_mod_cast hM) fun _ => le_rfl
      rw [e₄]
      exact (h.norm_close hk e₅ e₆).trans (weaken hc hC.le N)
    have e₇ := e₃.add hZ
    simp only [sub_add_cancel,zero_add] at e₇
    exact tendsto_nhds_unique (hYs.hasSum.comp box_atTop) (e₇.congr fun N => (e₁ N).symm)
  have hdom : Tendsto (fun R : ℕ => ∑' v, if v ∈ cells 0 (fun _ => (R:ℤ)) then translate hh v (crest X R v) else 0)
      atTop (𝓝 (∑' v, translate hh v (Y v))) := by
    refine tendsto_tsum_of_dominated_convergence hg (fun v => ?_) (.of_forall fun R v => ?_)
    · by_cases hv : ∃ j, v j < 0
      · rw [hYoff v hv,map_zero]
        refine tendsto_const_nhds.congr fun R => (ite_eq_right fun h₀ => ?_).symm
        obtain ⟨j,hj⟩ := hv
        exact absurd (mem_cells.mp h₀ j).1 (not_le.mpr hj)
      · push Not at hv
        obtain ⟨m,hm⟩ := (eventually_subset_box {v}).exists
        have hm := (box_mem_iff _ _).mp (hm (mem_singleton_self v))
        refine (((translate hh v).continuous.tendsto _).comp (hlim v)).congr' (eventually_atTop.mpr ⟨m,fun R hR => ?_⟩)
        exact (ite_eq_left (mem_cells.mpr fun j => ⟨hv j,(hm j).2.trans (by exact_mod_cast hR)⟩)).symm
    · split_ifs with h₀
      · have hv : 0 ≤ v := fun j => (mem_cells.mp h₀ j).1
        have e := translate_lp hh (crest_slim h hk' hc hC.le (R := R) hv).whole v
        exact (Meet.Reading.Orbit.Moment.two_le hk e.1).trans e.2
      · rw [norm_zero]
        positivity
  have hfin (R : ℕ) : (∑' v, if v ∈ cells 0 (fun _ => (R:ℤ)) then translate hh v (crest X R v) else 0) =
      ∑ v ∈ cells 0 fun _ => (R:ℤ), translate hh v (crest X R v) := by
    rw [tsum_eq_sum (s := cells 0 fun _ => (R:ℤ)) fun v hv => ite_eq_right hv]
    exact sum_congr rfl fun v hv => ite_eq_left hv
  have hsum : ∑' v, translate hh v (Y v) = Z + ∑ j, (translate hh (Pi.single j 1) (B j) - B j) := by
    have e := (hYs.hasSum.add hs).tsum_eq
    simp only [add_sub_cancel] at e
    rw [e,hZY]
  rw [← hsum]
  exact hdom.congr hfin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
