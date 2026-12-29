module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Prepare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sampled boxes meet typical paths beside a sparse record. Only
the number of free sites near the record enters, and it is charged to
the sparse part of the residence time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Filter Finset StatisticalMechanics MeasureTheory
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph ordinary)
open NonGaussian.Relative (clock)
open Window
open Window.Ramp (Gap Rate ball)
open Window.Ramp.Budget.Geometry (core belt padding Crosses)
open Window.Ramp.Budget.Plan
open Window.Ramp.Budget.Plan.Scale (State Growth step epsilon)
open Window.Bridge.Mesh (Transit threshold short unit pad_bound pin_split visited_pin core_empty words)
open scoped ENNReal

variable {D S V Λ : Finset Site} {c : Site} {R w : ℕ} {Q β σ η γ α C : ℝ}

theorem pinned_volume (h : Thin S Q) (g : Gap c R D) (hR : 1 ≤ R) (hw : 1 ≤ w) :
    (((belt g \ core g S w) \ S).card : ℝ) ≤ 8 * Q * (R:ℝ)^2 * w := by
  have hv : belt g ⊆ move c (box (2*R)) := by
    refine Subset.trans ?_ (Bridge.band_cover g)
    exact sdiff_subset_sdiff (Ramp.ball_mono (sub_le_self _ (by linarith [g.width_pos])))
      (Ramp.ball_mono (le_add_of_nonneg_right (by linarith [g.width_pos])))
  refine (h c R (8*w) hR (by omega) _ ((sdiff_subset.trans sdiff_subset).trans hv)
    fun x hx => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  obtain ⟨hx,hc⟩ := mem_sdiff.mp hx
  have he : ¬ ∀ y ∈ S, 8*(w:ℝ) < dist x y := fun h => hc (mem_filter.mpr ⟨hx,h⟩)
  push Not at he
  obtain ⟨y,hy,hd⟩ := he
  exact ⟨ho,y,hy,by push_cast; exact hd⟩

theorem pin_volume (hβ : 0 < β) (hβ' : 3*β ≤ 1) (hσ : 0 < σ) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {R : ℕ} {D V S : Finset Site} (g : Gap c R D),
      Thin S Q → N ≤ (R:ℝ) →
      ((core g S (padding R N β) \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      ((belt g \ (V ∪ (belt g ∩ S))).card:ℝ) ≤ (R:ℝ)^3 * N^(-min β (σ/2)) := by
  let δ := min β (σ/2)
  have hd : 0 < δ := lt_min hβ (half_pos hσ)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually_ge_atTop (1 + 16 * Q)] with N hn h
  intro c R D V S g ht hr hv
  have hp := zero_lt_one.trans_le hn
  have hR := Nat.one_le_cast.mp (hn.trans hr)
  obtain ⟨hw,hw'⟩ := pad_bound hn hβ' hr
  have hu := pinned_volume ht g hR hw
  have h₁ := Real.rpow_le_rpow_of_exponent_le hn
    (by linarith only [show δ ≤ σ/2 from min_le_right ..] : -σ ≤ -(2*δ))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hn
    (by linarith only [show δ ≤ β from min_le_left ..,hβ] : -(3*β) ≤ -(2*δ))
  have hx : (((belt g \ core g S (padding R N β)) \ S).card : ℝ) ≤
      16 * Q * ((R:ℝ)^3 * N^(-(2*δ))) := by
    have hy := hw'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg R)) (by norm_num))
    refine hu.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
    ring
  refine (Nat.cast_le.mpr (pin_split g _ _ (padding R N β))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (hv.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hx).trans ?_
  calc
    _ = (1 + 16 * Q) * ((R:ℝ)^3 * N^(-(2*δ))) := by ring
    _ ≤ N^δ * ((R:ℝ)^3 * N^(-(2*δ))) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.rpow_add hp,show δ + -(2*δ) = -δ by ring]

theorem crosses {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hβ : 100*η ≤ β) (hβ' : 3*β ≤ 1) (hσ : 100*η ≤ σ/2)
    (hγ : 0 < γ) (hγ' : 100*γ ≤ η) (k : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {D J V S Λ : Finset Site} {c : Site}
      (g : Gap c R D) (G : Gap c R J), Thin S Q →
      (R:ℝ)/2^i = N → 1/g.width ≤ N^γ → G.low ≤ g.low → g.high ≤ G.high →
      V ⊆ core g S (padding R N β) →
      ((core g S (padding R N β) \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      Transit ν g Λ N η k →
      Crosses ν G S V Λ (2^i) (threshold ν (2^i) N η) (1/N^k) := by
  have hb : 0 < β := by linarith only [hη,hβ]
  have hs : 0 < σ := by linarith only [hη,hσ]
  have hu : min β (σ/2) ≤ 1 := (min_le_left ..).trans (by linarith only [hβ'])
  filter_upwards [words hν ht hη (le_min hβ hσ) hu hγ hγ' k,pin_volume hb hβ' hs Q hQ]
    with N hw hp
  intro R i D J V S Λ c g G hl hr hg ha hb hv he h a b hx hy
  have hx' := Ramp.ball_mono ha (mem_sdiff.mp hx).1
  have hy' : b.val ∉ ball c R g.high :=
    fun hz => (mem_sdiff.mp hy).2 (Ramp.ball_mono hb hz)
  have hY := Bridge.band_cover G.right hy
  have hR : N ≤ (R:ℝ) := hr.symm.le.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
  obtain ⟨f,hf,hf'⟩ := h a b hx' hy' hY
  let U := V ∪ (belt g ∩ S)
  have hm : U ⊆ belt g := union_subset (hv.trans (filter_subset _ _)) inter_subset_left
  have hd := hw (J := ∅) (w := 0) (V := U) (Λ := Λ) g hr hg
  rw [core_empty] at hd
  have hsub : short ∅ (belt g) f (unit ν R/N^η) ⊆
      {h | (clock f).spent (belt g) h < unit ν R/N^η} := fun _ hh => hh.2
  obtain ⟨E,h₁,h₂⟩ := hd hm (hp g hl hR he) a b f hf hx' hy' hY
    ((measureReal_mono hsub).trans hf')
  refine ⟨E,h₁,fun u hu hj => ?_⟩
  have hc := h₂ u hu (by simp)
  unfold U at hc
  rwa [visited_pin g u hj] at hc

/-- One finite sample of true boxes works in every large volume. -/
theorem prepare {ν : State} {J : ℕ} (ht : Current.BoundedTwist) (h : Growth ν α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ epsilon α)
    (K : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (htr : a.transits ν K) :
    ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {D S : Finset Site} {c : Site} (g : Gap c R D),
      Thin S Q → (R:ℝ)/2^i = N → 1/g.width ≤ N^a.γ →
      ∃ t : Grid ν R N, t.Matches a C i ∧ 1/g.width ≤ N^t.β ∧
        ∀ Λ : Finset Site, move c (box (4*R)) ⊆ Λ →
          Bridge.Mean ν (t.law (t.U g S)) g.left.band g.right.band
            (fun ω => S ∪ t.A (t.U g S) ω) Λ R (2/N^K) := by
  filter_upwards [Ramp.Budget.Geometry.exponential a.cost K,
    crosses h.free ht a.time a.distance (by linarith only [a.small])
      a.boundary a.width a.transit K Q hQ, htr, grids h a.pos a.tiny hh hf] with N he hc hs hg
  intro R i D S c g hT hr hw
  obtain ⟨t,hα,hC,hβ,hj,hi⟩ := hg R (2^i) (one_le_pow₀ one_le_two)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hr)
  refine ⟨t,⟨hα,hC,hβ,hj,hi⟩,hw.trans (Real.rpow_le_rpow_of_exponent_le t.size.one
    (a.order.trans_eq hβ.symm)),fun Λ hΛ => ?_⟩
  have hv : move c (box (2*R)) ⊆ Λ :=
    Subset.trans (map_subset_map.mpr
      ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))) hΛ
  refine t.avoid g g hv (η := a.η) (by rwa [hα]) ?_
  have hs' := t.loss (Ramp.Budget.Geometry.core_cover g S t.w)
  change ((t.U g S \ t.V (t.U g S)).card : ℝ) ≤ R^3 * N^(-(t.σ/2)) at hs'
  rw [Grid.σ,hα,hj] at hs'
  rw [hi]
  refine hc g g hT hr hw le_rfl le_rfl ?_ ?_ (hs g hr hw hΛ)
  · rw [← hβ]
    exact Ramp.Budget.Geometry.allowed_subset
  · rw [← hβ]
    exact hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
