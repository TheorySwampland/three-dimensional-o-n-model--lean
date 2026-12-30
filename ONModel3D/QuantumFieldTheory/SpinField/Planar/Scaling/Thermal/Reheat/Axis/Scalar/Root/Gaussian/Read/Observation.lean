module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Zoom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! The readings of the fine nets define one tensor for each law. Its values
are the limits of the levels in the original unit, and all levels and zooms
approximate them uniformly in the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress (position)
open Read (Apart room_apart)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {U q γ ρ η c C : ℝ}

open scoped Classical in
/-- The value of one level in the original unit, or zero before it exists. -/
def levelValue (S : LatticeFamily) (Q : FieldLaw 2) (j : ℕ) {n : ℕ} (l : Fin n → Fin 2)
    (y : Config 2 n) (i t : Fin 3) : ℝ :=
  if h : ∃ V, d.Level S Q 1 one_pos j l y i t V then h.choose else 0

/-- The limiting tensor of all levels. -/
def limitTensor (S : LatticeFamily) (Q : FieldLaw 2) : Entries :=
  fun _ l y i t x => limUnder atTop fun j => d.levelValue S Q j l (relative y x) i t

theorem levelValue_spec {Q : FieldLaw 2} {j n : ℕ} {l : Fin n → Fin 2} {y : Config 2 n}
    {i t : Fin 3} (h : ∃ V, d.Level S Q 1 one_pos j l y i t V) :
    d.Level S Q 1 one_pos j l y i t (d.levelValue S Q j l y i t) := by
  rw [levelValue,dite_eq_left h]
  exact h.choose_spec

theorem level_tail (h : d.Changes S K U q γ) (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ n ≤ N, ∀ (l : Fin n → Fin 2)
      (y : Config 2 n), Apart (2*ρ) y → ∀ (i t : Fin 3) (V : ℝ),
        d.Level S Q 1 one_pos j l y i t V →
          |V - limUnder atTop (fun j => d.levelValue S Q j l y i t)| ≤ ε := by
  obtain ⟨e,_,hes,hstep⟩ := d.differ_step h hU hq hγ hS hg hη hc hC hK hKi one_pos hρ N
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hstep.and (d.size_eventually (r := 1) hρ))
  filter_upwards [eventually_ge_atTop J,
    (tendsto_sum_nat_add e).eventually_le_const hε] with j hj htail Q hQ n hn l y hy i t V hV
  let u (m : ℕ) := d.levelValue S Q (m+j) l y i t
  have hu (m : ℕ) : d.Level S Q 1 one_pos (m+j) l y i t (u m) :=
    d.levelValue_spec (d.level_exists hS hg hη hc hC one_pos hρ hρ' (hJ (m+j) (by omega)).2
      Q l hy i t)
  have hdist (m : ℕ) : dist (u m) (u m.succ) ≤ e (m+j) := by
    rw [dist_comm,Real.dist_eq]
    have := (hJ (m+j) (by omega)).1 Q hQ n hn l y hy i t (u m) (u (m+1)) (hu m)
      (by have := hu (m+1); rwa [Nat.add_right_comm] at this)
    exact this
  have hsum : Summable fun m => e (m+j) := (summable_nat_add_iff j).mpr hes
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hdist hsum)
  have hL' : Tendsto (fun j => d.levelValue S Q j l y i t) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat j).mp hL
  have h₀ := dist_le_tsum_of_dist_le_of_tendsto₀ _ hdist hsum hL
  rw [hL'.limUnder_eq,← Real.dist_eq,hV.unique d (by simpa only [zero_add] using hu 0) (hK hQ)]
  exact h₀.trans htail

theorem fits_of_level {Q : FieldLaw 2} {r : ℝ} (hr : 0 < r) {j m : ℕ} {F : Entries}
    {b : ℕ → Length.Band} {a z : ℕ → Spacing} (h : Realization S b (zoomMesh r hr ∘ a) z Q)
    (hv : ∀ n ≤ m, ∀ (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → relative y x ∈ room m n → ∀ i t, ∃ V,
        d.Level S Q r hr j l (relative y x) i t V ∧ |V - F n l y i t x| ≤ tolerance m / 2) :
    Fits b (zoomMesh r hr ∘ a) z (fun k => d.zoom (b k) (a k) (zoomMesh r hr (a k)) j) F m := by
  intro n hn l y x hi hroom i t
  obtain ⟨V,hV,hd⟩ := hv n hn l y x hi hroom i t
  have htol : 0 < tolerance m := by unfold tolerance; positivity
  by_contra! hbad
  let e (p : ℕ) := 1 / (p + 1 : ℝ)
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm (p : ℕ) : ∃ k ≥ p, ∃ w : Fin n → Site,
      dist (position (zoomMesh r hr (a k)) ∘ w) (relative y x) < e p ∧
      tolerance m < dist (entry (b k) (z k) (d.zoom (b k) (a k) (zoomMesh r hr (a k)) j i t) l w)
        (F n l y i t x) := by
    obtain ⟨k,hk,hm⟩ := ((hbad (e p) (by unfold e; positivity)).and_eventually
      (eventually_ge_atTop p)).exists
    obtain ⟨w,hw,hw'⟩ := hk
    exact ⟨k,hm,w,hw,hw'⟩
  choose k hk w hw he using hm
  have hk' := tendsto_atTop_mono hk tendsto_id
  have hlim := hV (b ∘ k) (a ∘ k) (z ∘ k) w (Infrared.Transit.Grid.subsequence h hk')
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun p => (hw p).le) ht))
  obtain ⟨p,hp⟩ := (Metric.tendsto_nhds.mp hlim (tolerance m / 2) (half_pos htol)).exists
  rw [← Real.dist_eq] at hd
  simp only [Function.comp_apply] at hp
  have := dist_triangle (entry (b (k p)) (z (k p))
    (d.zoom (b (k p)) (a (k p)) (zoomMesh r hr (a (k p))) j i t) l (w p)) V (F n l y i t x)
  linarith [he p]

/-- One tensor for every law of an invariant family is approximated by all
fine nets in all units. -/
theorem observations (h : d.Changes S K U q γ) (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K) :
    d.Observations S K (fun Q _ => d.limitTensor S Q) := by
  intro r hr m
  have hroom : ∃ ρ > (0:ℝ), ρ ≤ 1 ∧ ∀ n ≤ m, ∀ y ∈ room m n, Apart (2*ρ) y := by
    choose f hf hf' ha using fun n => room_apart m n
    obtain ⟨p,_,hp⟩ := (Finset.range (m+1)).exists_min_image f ⟨0,by simp⟩
    refine ⟨f p / 2,half_pos (hf p),by linarith [hf' p,hf p],fun n hn y hy => ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact apart_mono (ha n y hy y (by rw [dist_self]; exact hf n))
      (hp n (Finset.mem_range.mpr (by omega)))
  obtain ⟨ρ,hρ,hρ',hap⟩ := hroom
  have htol : 0 < tolerance m := by unfold tolerance; positivity
  filter_upwards [d.near_all h hU hq hγ hS hg hη hc hC hK hKi hr hr one_pos ρ hρ hρ' m
      (tolerance m/4) (by positivity),
    d.level_tail h hU hq hγ hS hg hη hc hC hK hKi hρ hρ' m (ε := tolerance m/4) (by positivity),
    d.size_eventually (r := r) hρ,d.size_eventually (r := 1) hρ] with j h₁ h₂ h₃ h₄
  intro Q hQ b a z
  dsimp only
  intro hreal
  refine d.fits_of_level hr hreal fun n hn l y x _ hroom i t => ?_
  have hy := hap n hn _ hroom
  obtain ⟨V,hV⟩ := d.level_exists hS hg hη hc hC hr hρ hρ' h₃ Q l hy i t
  obtain ⟨W,hW⟩ := d.level_exists hS hg hη hc hC one_pos hρ hρ' h₄ Q l hy i t
  refine ⟨V,hV,?_⟩
  have e₁ := h₁ Q hQ n hn l _ hy i t V W hV hW
  have e₂ := h₂ Q hQ n hn l _ hy i t W hW
  have := abs_sub_le V W (limUnder atTop fun j => d.levelValue S Q j l (relative y x) i t)
  rw [abs_sub_comm] at e₁
  change |V - limUnder atTop fun j => d.levelValue S Q j l (relative y x) i t| ≤ _
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
