module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Speed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Visit
import Mathlib.Tactic.Linarith

/-! At a scaling limit, the physical odd lattice widths used to
approximate a continuous restart stay in the same visit throughout
the common depth, uniformly over the entire terminal time cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Weight (actual)
open Meet.Restart (approach joint)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ} {m L : ℕ} {w D : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hΔ : Scales Q Δ) (hm : 0 < m)
    (hw : Meet.PositiveScale (axis ν S p Q m L) w)
    (hc : Common (axis ν S p Q m L) w D)

include hν hS hp hΔ hm in
theorem fixed_cells {V : Set (FieldLaw 2)} (hv : V ∈ 𝓝 Q) (L : ℕ) :
    ∀ᶠ n in axis ν S p Q m L,
      cell ν S p V (Real.log (width L)) (Real.log (width m)) n := by
  let s := Real.log (width L)
  let ℓ := Real.log (width m)
  have hℓ : 0 < ℓ := log_width hm
  have : (axis ν S p Q m L).IsCountablyGenerated :=
    probe_visit_countablyGenerated hν hS hp (vanishing_mesh s hℓ) Q
  by_contra! hf
  obtain ⟨n,hn,he⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨hn',hQ⟩ := (tendsto_probe_visit_iff hν hS hp (vanishing_mesh s hℓ)).mp hn
  have ht := (tendsto_time s hℓ).comp hn'
  have hwin := Equator.Orbit.fixed_window hν hS hp ht hQ.1 hΔ
    (mem_inf_of_right (preimage_mem_comap hv)) ℓ zero_lt_one
  obtain ⟨j,hj⟩ := hwin.exists
  apply he j
  intro x hx
  have hdist : |x - time s ℓ (n j)| ≤ ℓ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (sub_le_iff_le_add').mpr hx.2
  have hx' := (hj _ hdist).1
  rw [Function.comp_apply,show time s ℓ (n j) + (x-time s ℓ (n j)) = x by rw [add_comm,sub_add_cancel]] at hx'
  exact hx'

theorem rounded_top {l : Filter ℕ} {w D : ℕ → ℝ} (hw : Meet.PositiveScale l w)
    (hc : Common l w D) (hl : l ≤ atTop) (hm : 0 < m) (L M : ℕ) :
    let ℓ := Real.log (width m)
    let T := time (Real.log (width L)) ℓ
    ∀ᶠ n in l, ∀ x ≥ T n,
      ∀ i, M ≤ radius m (roundedRadius (Real.exp (x - ℓ * actual w D n))) i := by
  intro ℓ T
  have hh : ∀ᶠ s in atTop, (M:ℝ) * 2 ≤ Real.exp s :=
    Real.tendsto_exp_atTop.eventually_ge_atTop _
  filter_upwards [Seed.late hw hc hl (Real.log (width L)) (log_width hm) hh]
    with n hn x hx i
  induction i with
  | zero =>
    rw [radius,roundedRadius]
    exact Nat.le_floor ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (hn x hx))
  | succ i ih =>
    rw [radius,Recovery.Layer.Band.Tree.combine]
    exact ih.trans (Nat.le_add_left _ _)

include hν hS hp hΔ hm hw hc in
theorem rounded {P : ℕ → Prop} (hP : ∀ᶠ j in approach ν S p Q, P j) :
    let ℓ := Real.log (width m)
    let T := time (Real.log (width L)) ℓ
    ∀ᶠ n in axis ν S p Q m L, let k := actual w D n
      ∀ x ∈ Set.Icc (T n) (T (n+1)),
      ∀ i ≤ k, P (radius m (roundedRadius (Real.exp (x-ℓ*k))) i) := by
  intro ℓ T
  obtain ⟨a,ha,b,hb,hs⟩ := eventually_inf.mp hP
  obtain ⟨V,hV,hb'⟩ := mem_comap.mp hb
  obtain ⟨M,hM⟩ := eventually_atTop.mp ha
  have hv := fixed_cells hν hS hp hΔ hm hV L
  have hf := hc.physical hw (log_width hm) hv 4
  filter_upwards [hf,rounded_top hw hc inf_le_left hm L M,round_time hw hc hm L 0]
    with n hcell htop htime
  intro k x hx i hi
  let r := radius m (roundedRadius (Real.exp (x-ℓ*k))) i
  refine hs r ⟨hM r (htop x hx.1 i),hb' ?_⟩
  have hm' : Meet.Restart.mesh r = spacing (Real.log (width r)) := by
    apply Subtype.ext
    change (width r:ℝ)⁻¹ = Real.exp (-Real.log (width r))
    rw [Real.exp_neg,Real.exp_log (Nat.cast_pos.mpr (width_pos _))]
  change law ν S (probeUnit ν S p) (Meet.Restart.mesh r) ∈ V
  rw [hm']
  exact hcell _ ((htime x hx).2.2 i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
